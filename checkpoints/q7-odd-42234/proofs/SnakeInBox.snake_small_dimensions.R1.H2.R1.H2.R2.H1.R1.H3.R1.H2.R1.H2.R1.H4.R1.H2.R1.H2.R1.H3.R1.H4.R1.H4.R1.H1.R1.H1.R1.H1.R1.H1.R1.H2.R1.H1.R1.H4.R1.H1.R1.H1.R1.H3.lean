import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2473645 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 8892402629997261095088) (lf 286727) (lf 286727)) (node (lf 3557105701) (lf 116560715481146) (lf 3557105701) (lf 3557105701)) (lf 17248526521) (lf 122610379350171)) (node (node (lf 1695903) (lf 3244301) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 15638143185) (lf 123710025162959)) (node (node (lf 100615582834835) (lf 12080685108) (lf 100615582834835) (lf 100615582834835)) (lf 29140480991253) (lf 14966972615) (lf 59380607778852)) (node (node (lf 4093878293) (lf 14227767313) (lf 4093878293) (lf 4093878293)) (lf 105016045559963) (lf 990909030104334484) (lf 7584194605))) (node (node (node (lf 172037) (lf 8120893496) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 138552693194836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5570601027) (lf 53332555816989)) (node (node (lf 5570207763) (lf 3178785) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 113813212455107) (lf 436899747296051232)) (node (node (lf 31337759301653) (lf 15704563818) (lf 31337759301653) (lf 31337759301653)) (lf 846776247694688404) (lf 16174948557) (lf 1071984270166769830)) (node (node (lf 2080595991) (lf 16912449553) (lf 2080595991) (lf 2080595991)) (lf 68723570860085) (lf 122609976533143) (lf 1135039063399170220))) (node (node (node (lf 684626317392527492) (lf 8389361724) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3837174995301750325284) (lf 131956428636256) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 5704818755) (lf 123709890977997)) (node (node (lf 46732801122323) (lf 3195205) (lf 46732801122323) (lf 46732801122323)) (lf 62125695672361) (lf 7315497035) (lf 8302034753247350751392)) (node (node (lf 119307817394325) (lf 12080701492) (lf 119307817394325) (lf 119307817394325)) (lf 1515577) (lf 14295916739) (lf 16712081641)) (node (node (lf 53328528777241) (lf 12214255656) (lf 53328528777241) (lf 53328528777241)) (lf 12685058205) (lf 66526963769369) (lf 132507192058031))) (node (node (node (lf 918828892453732484) (lf 17249050849) (lf 918828892453732484) (lf 918828892453732484)) (lf 129205167038635) (lf 15503777987) (lf 9298167940976811278492)) (node (node (lf 6641530511650192507012) (lf 3342685) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840787) (lf 15906611405) (lf 15504007363)) (node (node (lf 102815008792731) (lf 15704580202) (lf 102815008792731) (lf 102815008792731)) (lf 12416639129) (lf 48933972254741) (lf 129207851638955)) (node (node (lf 11208532131) (lf 123157382692916) (lf 11208532131) (lf 11208532131)) (lf 12819292319) (lf 136903762026649) (lf 141303419363565)))) (node (node (node (node (lf 1204357) (lf 811091) (lf 1204357) (lf 1204357)) (node (lf 98967120789636) (lf 126456320278586) (lf 98967120789636) (lf 98967120789636)) (lf 12416589985) (lf 122610245066907)) (node (node (lf 139273) (lf 3162383) (lf 139273) (lf 139273)) (lf 12684992683) (lf 1044949476048404616) (lf 1008928926708973774)) (node (node (lf 118209782161559) (lf 12483338298) (lf 118209782161559) (lf 118209782161559)) (lf 252230719546621972) (lf 1712209) (lf 495453140528414758)) (node (node (lf 10537361557) (lf 14630469649) (lf 10537361557) (lf 10537361557)) (lf 105015911276715) (lf 48934106488855) (lf 8389500973))) (node (node (node (lf 1220741) (lf 141303956185273) (lf 1220741) (lf 1220741)) (node (lf 127005875298467) (lf 128657222615126) (lf 127005875298467) (lf 127005875298467)) (lf 6644359235) (lf 68725718605901)) (node (node (lf 10403094675) (lf 3211559) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 129206375243971) (lf 123710025212065)) (node (node (lf 48930482233365) (lf 16644087928) (lf 48930482233365) (lf 48930482233365)) (lf 279253966913945622) (lf 1728595) (lf 8121032807)) (node (node (lf 10805829783) (lf 100065759117336) (lf 10805829783) (lf 10805829783)) (lf 68723570810909) (lf 999917878962077846) (lf 7584211047))) (node (node (node (lf 368669) (lf 141304224522429) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 131956831289446) (lf 1400875) (lf 1400875)) (lf 14295802051) (lf 139103053766869)) (node (node (lf 46732801187861) (lf 3211591) (lf 46732801187861) (lf 46732801187861)) (lf 16174686383) (lf 6241755205) (lf 9445746396616225063072)) (node (node (lf 7969822190145161576596) (lf 12483354682) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772715033) (lf 14430134419) (lf 59930565173291)) (node (node (lf 15100813471) (lf 14630469672) (lf 15100813471) (lf 15100813471)) (lf 139100905971885) (lf 119311441764505) (lf 1080995317913796782))) (node (node (node (lf 253959) (lf 17248952545) (lf 253959) (lf 253959)) (lf 129205167022243) (lf 118211393151171) (lf 53332690034775)) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148170899) (lf 5436465223) (lf 1053968771877191842)) (node (node (lf 102815008776339) (lf 16644104312) (lf 102815008776339) (lf 102815008776339)) (lf 16711622837) (lf 396363501956268052) (lf 1062978719843958954)) (node (node (lf 11476983971) (lf 136351522422836) (lf 11476983971) (lf 11476983971)) (lf 12819341497) (lf 16711884953) (lf 132507192074417)))) (node (node (node (node (lf 1335431) (lf 1859795) (lf 1335431) (lf 1335431)) (node (lf 25841275035683) (lf 138550948364346) (lf 25841275035683) (lf 25841275035683)) (lf 1153025970829459632) (lf 999920078253867162)) (node (node (lf 1187977) (lf 3195157) (lf 1187977) (lf 1187977)) (lf 15906250925) (lf 1663051) (lf 1004422578034032798)) (node (node (lf 118209782210711) (lf 14362386518) (lf 118209782210711) (lf 118209782210711)) (lf 101716973740181) (lf 12396716465226540220432) (lf 128108608643239)) (node (node (lf 12684894365) (lf 15435874321) (lf 12684894365) (lf 12684894365)) (lf 855787295844221098) (lf 423386749323591702) (lf 139104127639757))) (node (node (node (lf 188423) (lf 140754200232120) (lf 188423) (lf 188423)) (node (lf 1035927981061849222) (lf 123159932829786) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 13624713411) (lf 53332555767837)) (node (node (lf 12013723795) (lf 3309867) (lf 12013723795) (lf 12013723795)) (lf 12819226795) (lf 129207314800843) (lf 141302345490641)) (node (node (lf 88520954929301) (lf 1187847) (lf 88520954929301) (lf 88520954929301)) (lf 101717107859607) (lf 5704933395) (lf 66527500754985)) (node (node (lf 12819095707) (lf 119856968712216) (lf 12819095707) (lf 12819095707)) (lf 12685107357) (lf 66526426882133) (lf 61030076833871))) (node (node (node (lf 1417361) (lf 140754468700348) (lf 1417361) (lf 1417361)) (node (lf 58827831861283) (lf 136355146301546) (lf 58827831861283) (lf 58827831861283)) (lf 1630279) (lf 123709890928845)) (node (node (lf 99516071190675) (lf 3244363) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 13758980293) (lf 811075)) (node (node (lf 1269787) (lf 14362402902) (lf 1269787) (lf 1269787)) (lf 66524279119913) (lf 1744981) (lf 131407546245347)) (node (node (lf 8264866511433774596240) (lf 16107044904) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4228341815) (lf 16711885015) (lf 1974385))) (node (node (node (lf 9961593105864873607174) (lf 3195139) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064422562) (lf 8486466157489704943750) (lf 6510338127)) (node (node (lf 30238650343447) (lf 1187845) (lf 30238650343447) (lf 30238650343447)) (lf 12550824099) (lf 4058707078566841499718) (lf 7315677221)) (node (node (lf 837756402579759250) (lf 10201735192) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064487979) (lf 121510599237829) (lf 68727060930667)) (node (node (lf 15235113123) (lf 117659958689846) (lf 15235113123) (lf 15235113123)) (lf 12819308721) (lf 51133398278171) (lf 132507057856721)))) (node (node (node (node (lf 1597603) (lf 2039929) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 126458065109076) (lf 56628003282983) (lf 56628003282983)) (lf 1153024871049330848) (lf 1810525)) (node (node (lf 1204243) (lf 3162395) (lf 1204243) (lf 1204243)) (lf 8707709976289488486564) (lf 58829979639883) (lf 436900847076180048)) (node (node (lf 7896026205551489900678) (lf 15033475168) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103915996881045) (lf 15101206735) (lf 131407143297191)) (node (node (lf 14832607389) (lf 16107044881) (lf 14832607389) (lf 14832607389)) (lf 855786745484361882) (lf 119311441748119) (lf 1135039063399416012))) (node (node (node (lf 1237127) (lf 2072701) (lf 1237127) (lf 1237127)) (node (lf 57728185999399) (lf 136354072559706) (lf 57728185999399) (lf 57728185999399)) (lf 15235342531) (lf 68725718556701)) (node (node (lf 7748434236364146507923) (lf 3227961) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040583343) (lf 1679437) (lf 141302345474257)) (node (node (lf 119307817394327) (lf 10201653272) (lf 119307817394327) (lf 119307817394327)) (lf 855785096552530070) (lf 6107586627) (lf 66528037642281)) (node (node (lf 14966841503) (lf 131951596797976) (lf 14966841503) (lf 14966841503)) (lf 139100906021045) (lf 66526426882073) (lf 132507192090855))) (node (node (node (lf 1679493) (lf 141304224751841) (lf 1679493) (lf 1679493)) (node (lf 102816082665643) (lf 138555109113976) (lf 102816082665643) (lf 102816082665643)) (lf 12027664488512300269574) (lf 139103322218653)) (node (node (lf 99516339658901) (lf 3178833) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 14832771277) (lf 6913024035)) (node (node (lf 50031738707987) (lf 15033491552) (lf 50031738707987) (lf 50031738707987)) (lf 11511308765289750265880) (lf 51132995624981) (lf 130307900137643)) (node (node (lf 2886000675) (lf 102266661453876) (lf 2886000675) (lf 2886000675)) (lf 12819325111) (lf 136904298930389) (lf 508967238280806448))) (node (node (node (lf 1302663) (lf 3326211) (lf 1302663) (lf 1302663)) (lf 7315234859) (lf 15637995657) (lf 6376054815)) (node (node (lf 47832446984211) (lf 10201636888) (lf 47832446984211) (lf 47832446984211)) (lf 33538930286643) (lf 16040730831) (lf 59380608024644)) (node (node (lf 1946378261) (lf 12080783412) (lf 1946378261) (lf 1946378261)) (lf 279256166205636634) (lf 990910679573217476) (lf 7315742797)) (node (node (lf 2751766563) (lf 128655075131446) (lf 2751766563) (lf 2751766563)) (lf 17248542897) (lf 414381199000682522) (lf 141303419314353))))) (node (node (node (node (node (lf 286739) (lf 9445818464107209818288) (lf 286739) (lf 286739)) (node (lf 3557138469) (lf 117660227125306) (lf 3557138469) (lf 3557138469)) (lf 12685025441) (lf 121510733439179)) (node (node (lf 1695919) (lf 3260685) (lf 1695919) (lf 1695919)) (lf 3984766962290204688420) (lf 15638077577) (lf 123710025162911)) (node (node (lf 118207768879251) (lf 12214255621) (lf 118207768879251) (lf 118207768879251)) (lf 33538930286629) (lf 16040714439) (lf 1892455)) (node (node (lf 6241361941) (lf 14228267092) (lf 6241361941) (lf 6241361941)) (lf 103916399648939) (lf 990910679573102740) (lf 68727060930637))) (node (node (node (lf 303109) (lf 66527433523256) (lf 303109) (lf 303109)) (node (lf 88859811120685952352403462) (lf 119861129461846) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6644342851) (lf 51133398294605)) (node (node (lf 1812127763) (lf 3211553) (lf 1812127763) (lf 1812127763)) (lf 3154468903) (lf 120410416455883) (lf 123710025212121)) (node (node (lf 48929945346069) (lf 16107044869) (lf 48929945346069) (lf 48929945346069)) (lf 846777897163456660) (lf 132506252353741) (lf 1071983720075411622)) (node (node (lf 4228112411) (lf 16912621692) (lf 4228112411) (lf 4228112411)) (lf 68723570860077) (lf 999917878962176198) (lf 1957999))) (node (node (node (lf 237585) (lf 68726725247036) (lf 237585) (lf 237585)) (node (lf 3837138962656239321096) (lf 136354475212896) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 5704884293) (lf 139103322218715)) (node (node (lf 29139004497941) (lf 3227973) (lf 29139004497941) (lf 29139004497941)) (lf 11215841098488869093392) (lf 5436448837) (lf 9445746397716005191840)) (node (node (lf 119309428007061) (lf 12214255623) (lf 119309428007061) (lf 119309428007061)) (lf 31339772813353) (lf 14295916691) (lf 136355549880550)) (node (node (lf 10625473221738958618640) (lf 12482723880) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 16980091061) (lf 123709622509781) (lf 131407411994831))) (node (node (node (lf 253969) (lf 141303956250849) (lf 253969) (lf 253969)) (lf 102816082649251) (lf 14430101703) (lf 9298154428528259072156)) (node (node (lf 7822122132367603810436) (lf 3318163) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282405043) (lf 8707854109071898132676) (lf 15504007331)) (node (node (lf 120407194837147) (lf 16107044871) (lf 120407194837147) (lf 120407194837147)) (lf 16711622839) (lf 51132995510293) (lf 1071986469458690250)) (node (node (lf 11476967587) (lf 126455917625396) (lf 11476967587) (lf 11476967587)) (lf 105015911309487) (lf 16711950553) (lf 132507192107217)))) (node (node (node (node (lf 1335429) (lf 811059) (lf 1335429) (lf 1335429)) (node (lf 810742502000967812) (lf 128655343566906) (lf 810742502000967812) (lf 810742502000967812)) (lf 17248493745) (lf 122610245001371)) (node (node (lf 270353) (lf 3211535) (lf 270353) (lf 270353)) (lf 15906218155) (lf 1044953874094915720) (lf 1008928926708973726)) (node (node (lf 100615985488019) (lf 14227767301) (lf 100615985488019) (lf 100615985488019)) (lf 270245118056103956) (lf 62128917192783) (lf 468430992672604198)) (node (node (lf 12684861595) (lf 14630920282) (lf 12684861595) (lf 12684861595)) (lf 105015911276699) (lf 47834326425623) (lf 139104396091627))) (node (node (node (lf 1351813) (lf 141303956054201) (lf 1351813) (lf 1351813)) (node (lf 127005875364007) (lf 131955757547606) (lf 127005875364007) (lf 127005875364007)) (lf 5570650179) (lf 68725718605853)) (node (node (lf 12013707411) (lf 3162411) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 129207314784459) (lf 123710025179345)) (node (node (lf 48929945329673) (lf 16912449541) (lf 48929945329673) (lf 48929945329673)) (lf 252231819058266134) (lf 5839167571) (lf 7047274537)) (node (node (lf 12819112095) (lf 102264782405656) (lf 12819112095) (lf 12819112095)) (lf 11658617006051033448476) (lf 999917328870719638) (lf 7584211023))) (node (node (node (lf 630829) (lf 139104127525053) (lf 630829) (lf 630829)) (node (lf 32438747504683) (lf 136354877866086) (lf 32438747504683) (lf 32438747504683)) (lf 117111747289283) (lf 121510733455517)) (node (node (lf 83417800140907063963435012) (lf 3227975) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16174686381) (lf 7315497029) (lf 1859683)) (node (node (lf 7969822186296669536392) (lf 14227767303) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136297) (lf 14698569923) (lf 495455339820105802)) (node (node (lf 10805813401) (lf 15033172008) (lf 10805813401) (lf 10805813401)) (lf 139100905971869) (lf 15101272279) (lf 1080995317913600174))) (node (node (node (lf 385055) (lf 1157563659344281824) (lf 385055) (lf 385055)) (lf 837765199746654370) (lf 127007486173379) (lf 6510338139)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 12550856883) (lf 5302214727) (lf 7047241797)) (node (node (lf 120407194820755) (lf 16912449543) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 414377900465750036) (lf 1071985919098699946)) (node (node (lf 12013854883) (lf 138550545711156) (lf 12013854883) (lf 12013854883)) (lf 12819341489) (lf 9150593986187843240088) (lf 141303419363537)))) (node (node (node (node (lf 1597575) (lf 1859763) (lf 1597575) (lf 1597575)) (node (lf 30239321546787) (lf 117661971955796) (lf 30239321546787) (lf 30239321546787)) (lf 1153025970829459616) (lf 999920078253801626)) (node (node (lf 1319057) (lf 3227925) (lf 1319057) (lf 1319057)) (lf 12684992677) (lf 58829979623499) (lf 1843297)) (node (node (lf 6715326495144419672198) (lf 14630469637) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103915996995733) (lf 14027448525) (lf 131407277777095)) (node (node (lf 14832378013) (lf 15436226662) (lf 14832378013) (lf 14832378013)) (lf 855787295844221082) (lf 396364601467912214) (lf 139104127639725))) (node (node (node (lf 319495) (lf 136904768684216) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 126458467762266) (lf 26940786663461) (lf 26940786663461)) (lf 14161584323) (lf 68725987057741)) (node (node (lf 14161207443) (lf 3211569) (lf 14161207443) (lf 14161207443)) (lf 16040452267) (lf 129207314768067) (lf 123710025113761)) (node (node (lf 84122774184073) (lf 1105937) (lf 84122774184073) (lf 84122774184073)) (lf 105015642841239) (lf 6107619411) (lf 8121098345)) (node (node (lf 14966579355) (lf 123155503644696) (lf 14966579355) (lf 14966579355)) (lf 16980091067) (lf 48934106603545) (lf 7449960527))) (node (node (node (lf 1679505) (lf 139104060407996) (lf 1679505) (lf 1679505)) (node (lf 10994520702001000833058) (lf 138554169589866) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630151012419) (lf 139103322218709)) (node (node (lf 117108257235091) (lf 3260747) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 14832738507) (lf 811043)) (node (node (lf 50031738724379) (lf 14630469639) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119897) (lf 48933972369477) (lf 131407546245323)) (node (node (lf 1335331) (lf 16643981352) (lf 1335331) (lf 1335331)) (lf 4228341807) (lf 14564384921) (lf 508967238281003088))) (node (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 15637995717) (lf 6510338079)) (node (node (lf 47830836387863) (lf 1089553) (lf 47830836387863) (lf 47830836387863)) (lf 12550824083) (lf 14027448523) (lf 6644342821)) (node (node (lf 981871590655615122) (lf 327697) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064487963) (lf 121510599237781) (lf 62129722712141)) (node (node (lf 8338730055520019054755) (lf 119858981978166) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12819308705) (lf 423388948615282762) (lf 132507057856689)))) (node (node (node (node (lf 873787397950718084) (lf 66527500640313) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540153895) (lf 128657088397396) (lf 56628540153895) (lf 56628540153895)) (lf 1597507) (lf 53332555817045)) (node (node (lf 1543675923) (lf 3195163) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 58829979607107) (lf 436900847076180000)) (node (node (lf 7896026205551422750854) (lf 15435874309) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 846777897163571364) (lf 16174948559) (lf 1071984270166999238)) (node (node (lf 8117414157133615939732) (lf 16107315312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 122610110881991) (lf 1135039063399415980))) (node (node (node (lf 1368199) (lf 68726792364093) (lf 1368199) (lf 1368199)) (node (lf 31339370061861) (lf 138553095848026) (lf 31339370061861) (lf 31339370061861)) (lf 8338874188302428700867) (lf 105180088500219139439820828)) (node (node (lf 1220629) (lf 3277117) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 5436448843) (lf 123709890896033)) (node (node (lf 101715094462601) (lf 327687) (lf 101715094462601) (lf 101715094462601)) (lf 828762948696850582) (lf 6107586579) (lf 136905372803303)) (node (node (lf 8191210140627843104918) (lf 136349643374616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021037) (lf 66526963769429) (lf 132507192090831))) (node (node (node (lf 1417373) (lf 17249050873) (lf 1417373) (lf 1417373)) (lf 129204361732267) (lf 12027736546106338197510) (lf 139103053717709)) (node (node (lf 117108525703317) (lf 3211601) (lf 117108525703317) (lf 117108525703317)) (lf 3691405347) (lf 15906513101) (lf 7181459523)) (node (node (lf 10404224882845128286226) (lf 15435874311) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416639157) (lf 46734814781461) (lf 131407411962059)) (node (node (lf 3422871587) (lf 116560312827956) (lf 3422871587) (lf 3422871587)) (lf 12819325103) (lf 123709622493337) (lf 508967238012370992))) (node (node (node (lf 1433735) (lf 3211529) (lf 1433735) (lf 1433735)) (lf 3288703013) (lf 15638077637) (lf 123710025195735)) (node (node (lf 47832447049751) (lf 327685) (lf 47832447049751) (lf 47832447049751)) (lf 31339638579237) (lf 13893198023) (lf 59380608024612)) (node (node (lf 4093878299) (lf 12214255633) (lf 4093878299) (lf 4093878299)) (lf 270248416591036442) (lf 8117540287063797563540) (lf 7315742765)) (node (node (lf 3557072931) (lf 131953610063926) (lf 3557072931) (lf 3557072931)) (lf 17248542881) (lf 423388398255423514) (lf 132506789224625))))) (node (node (node (node (node (lf 548899) (lf 9445818464106941382832) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 119859250413626) (lf 99517413499043) (lf 99517413499043)) (lf 17248526513) (lf 121510733439131)) (node (node (lf 927837191354318982) (lf 3293453) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686315) (lf 1044953874766020804) (lf 122610245099727)) (node (node (lf 100615985504407) (lf 12214902838) (lf 100615985504407) (lf 100615985504407)) (lf 270246767524986916) (lf 16040845519) (lf 57731273482311)) (node (node (lf 6241624093) (lf 14362001425) (lf 6241624093) (lf 6241624093)) (lf 103916399648923) (lf 1761367) (lf 68727060930605))) (node (node (node (lf 565253) (lf 66527433523256) (lf 565253) (lf 565253)) (node (lf 100617059360931) (lf 123159664394326) (lf 100617059360931) (lf 100617059360931)) (lf 5033746499) (lf 68725718605909)) (node (node (lf 3422773267) (lf 3277089) (lf 3422773267) (lf 3422773267)) (lf 4228243499) (lf 129206509478091) (lf 123710025212113)) (node (node (lf 48932092846103) (lf 16107217008) (lf 48932092846103) (lf 48932092846103)) (lf 1499191) (lf 16175079633) (lf 1908841)) (node (node (lf 6375596059) (lf 10200875032) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 999917878962176150) (lf 62129856929895))) (node (node (node (lf 368657) (lf 68726725247036) (lf 368657) (lf 368657)) (node (lf 3837174991453258285064) (lf 138553498501216) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 11953868503918561476612) (lf 123709890977949)) (node (node (lf 46731190542357) (lf 3342661) (lf 46731190542357) (lf 46731190542357)) (lf 11879702701) (lf 6241787981) (lf 9445746397716005126304)) (node (node (lf 6789122479188201341064) (lf 12214919222) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772813337) (lf 14698602707) (lf 1925227)) (node (node (lf 10805829785) (lf 14227767336) (lf 10805829785) (lf 10805829785)) (lf 16980091053) (lf 14564384981) (lf 131407411994799))) (node (node (node (lf 385041) (lf 17249018097) (lf 385041) (lf 385041)) (lf 129204361715875) (lf 15503843527) (lf 9298167940976408625308)) (node (node (lf 7822230218758660702340) (lf 3285391) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550840499) (lf 1695823) (lf 15772442819)) (node (node (lf 102814874558611) (lf 16107233392) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297241) (lf 414379549934633028) (lf 1071986469458690218)) (node (node (lf 12013838499) (lf 128654940913716) (lf 12013838499) (lf 12013838499)) (lf 105015911309471) (lf 15101272217) (lf 132507192107185)))) (node (node (node (node (lf 1597573) (lf 679987) (lf 1597573) (lf 1597573)) (node (lf 98967590576260) (lf 131953878499386) (lf 98967590576260) (lf 98967590576260)) (lf 17248493729) (lf 120410684874907)) (node (node (lf 401425) (lf 3244303) (lf 401425) (lf 401425)) (lf 11879686309) (lf 1044953874766020744) (lf 1008928926708908190)) (node (node (lf 118208171532435) (lf 14228168788) (lf 118208171532435) (lf 118208171532435)) (lf 270246767524872212) (lf 62128917192781) (lf 495453140528185382)) (node (node (lf 14832345243) (lf 15033171985) (lf 14832345243) (lf 14832345243)) (lf 105015911211163) (lf 423386749323591750) (lf 132507057873101))) (node (node (node (lf 1613957) (lf 140754200363224) (lf 1613957) (lf 1613957)) (node (lf 819750800901554310) (lf 136353804124246) (lf 819750800901554310) (lf 819750800901554310)) (lf 6644392003) (lf 53332555767885)) (node (node (lf 14161191059) (lf 3244331) (lf 14161191059) (lf 14161191059)) (lf 16040468655) (lf 120410416439491) (lf 141302345490649)) (node (node (lf 3246879172297385738248) (lf 16912523388) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 279253416822489110) (lf 6107603027) (lf 66528037642343)) (node (node (lf 14966595743) (lf 116558433779736) (lf 14966595743) (lf 14966595743)) (lf 12685107381) (lf 1777753) (lf 7584210991))) (node (node (node (lf 9887797121271134814212) (lf 140754468831452) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 32438613270563) (lf 138553901154406) (lf 32438613270563) (lf 32438613270563)) (lf 14295867589) (lf 139103053766861)) (node (node (lf 83418980732527781374738436) (lf 3342663) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1080961229026328720) (lf 7315628109) (lf 843875)) (node (node (lf 7969822190145161576584) (lf 14228185172) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136281) (lf 14698569875) (lf 495455339820105770)) (node (node (lf 15100813469) (lf 15435874344) (lf 15100813469) (lf 15100813469)) (lf 9298010295745849426076) (lf 136904298930391) (lf 1080995317645164718))) (node (node (node (lf 647199) (lf 3162371) (lf 647199) (lf 647199)) (lf 1053937981860438178) (lf 127008023044291) (lf 53332690001999)) (node (node (lf 30238247673875) (lf 1105925) (lf 30238247673875) (lf 30238247673875)) (lf 12282388643) (lf 6375989319) (lf 7047241765)) (node (node (lf 120409073901723) (lf 16912539772) (lf 120409073901723) (lf 120409073901723)) (lf 16711622809) (lf 414379549934518292) (lf 1941613)) (node (node (lf 15235080355) (lf 102266795671606) (lf 15235080355) (lf 15235080355)) (lf 12819341473) (lf 1794139) (lf 141303419363505)))) (node (node (node (node (lf 1335443) (lf 1728691) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 119860995244116) (lf 56627600613411) (lf 56627600613411)) (lf 1153025970829394080) (lf 990912328639266970)) (node (node (lf 1450129) (lf 3277077) (lf 1450129) (lf 1450129)) (lf 15906218149) (lf 50033081278531) (lf 53332690051161)) (node (node (lf 7895918115861830975622) (lf 14630821978) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 99517816152213) (lf 123709085573325) (lf 131407277777063)) (node (node (lf 12684861589) (lf 15704342545) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 423386749323493398) (lf 139104396091597))) (node (node (node (lf 581639) (lf 1153058409375531192) (lf 581639) (lf 581639)) (node (lf 31338833174565) (lf 128657491050586) (lf 31338833174565) (lf 31338833174565)) (lf 15235326147) (lf 68725987057693)) (node (node (lf 12013756563) (lf 3309873) (lf 12013756563) (lf 12013756563)) (lf 12819226791) (lf 981897982156300482) (lf 141302345490593)) (node (node (lf 101715094462613) (lf 1187975) (lf 101715094462613) (lf 101715094462613)) (lf 105015642742935) (lf 5839151171) (lf 7584161833)) (node (node (lf 12819095703) (lf 126454038577176) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 66526963769431) (lf 7449927759))) (node (node (node (lf 1286277) (lf 1153060608667254972) (lf 1286277) (lf 1286277)) (node (lf 10994736874783114616866) (lf 136355548954736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630687883331) (lf 123709890928797)) (node (node (lf 117108525670547) (lf 3293515) (lf 117108525670547) (lf 117108525670547)) (lf 3557187619) (lf 15906480331) (lf 7181492323)) (node (node (lf 32437673615379) (lf 14630838362) (lf 32437673615379) (lf 32437673615379)) (lf 66524279021593) (lf 48933972369429) (lf 131407546245291)) (node (node (lf 2617548835) (lf 16912449576) (lf 2617548835) (lf 2617548835)) (lf 4228341791) (lf 136903762043033) (lf 508967238281003056))) (node (node (node (lf 1433745) (lf 3227907) (lf 1433745) (lf 1433745)) (lf 3288703019) (lf 14564335815) (lf 6376087639)) (node (node (lf 47832447000599) (lf 1187973) (lf 47832447000599) (lf 47832447000599)) (lf 6863008549520194945170) (lf 14027448519) (lf 7315726373)) (node (node (lf 981886983952621714) (lf 1187880) (lf 981886983952621714) (lf 981886983952621714)) (lf 32439015923739) (lf 119311307415701) (lf 62129722712109)) (node (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (lf 17248542905) (lf 423388948615282714) (lf 132507057660081)))) (node (node (node (node (lf 1089541) (lf 8121024600) (lf 1089541) (lf 1089541)) (node (lf 56628540137507) (lf 131955623329876) (lf 56628540137507) (lf 56628540137507)) (lf 4765294659) (lf 53332555817037)) (node (node (lf 1812111379) (lf 3244315) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 12175256455500821782594) (lf 436900847076114464)) (node (node (lf 1253401) (lf 15436128358) (lf 1253401) (lf 1253401)) (lf 846777897163571348) (lf 132506252353743) (lf 1071984270166999206)) (node (node (lf 2214846491) (lf 16643981329) (lf 2214846491) (lf 2214846491)) (lf 33539064504365) (lf 122610110881943) (lf 1080994218401956012))) (node (node (node (lf 1630343) (lf 8389492828) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 126458870415456) (lf 26940786647049) (lf 26940786647049)) (lf 1613893) (lf 105181121517887267174711324)) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 5167996997) (lf 141302345474209)) (node (node (lf 119309428007063) (lf 1105960) (lf 119309428007063) (lf 119309428007063)) (lf 855785096552431766) (lf 14430150867) (lf 16175145191)) (node (node (lf 1318945) (lf 138548666662936) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 53332287332377) (lf 132507192090799))) (node (node (node (lf 1679517) (lf 141304224686305) (lf 1679517) (lf 1679517)) (lf 102815948431523) (lf 13893165251) (lf 139103053717661)) (node (node (lf 117110136316053) (lf 3342673) (lf 117110136316053) (lf 117110136316053)) (lf 3691405331) (lf 14832738501) (lf 7181459491)) (node (node (lf 10404368998033204142098) (lf 15436144742) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974297) (lf 51133264076869) (lf 131407411962027)) (node (node (lf 6644129827) (lf 117659824472116) (lf 6644129827) (lf 6644129827)) (lf 12819325087) (lf 16711885013) (lf 508966138500743216))) (node (node (node (lf 1695879) (lf 3178765) (lf 1695879) (lf 1695879)) (lf 4094009381) (lf 15638143173) (lf 123710025195727)) (node (node (lf 84022336846697872777953286) (lf 1089576) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33538661834789) (lf 14966972619) (lf 57181181870116)) (node (node (lf 6241361947) (lf 12215001142) (lf 6241361947) (lf 6241361947)) (lf 279255615845777434) (lf 990910679573217428) (lf 8389533805)) (node (node (lf 29140078370853) (lf 136351656640566) (lf 29140078370853) (lf 29140078370853)) (lf 12685090993) (lf 122610379350227) (lf 9445818464107210014928))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9445818463007429755056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 94569074278532) (lf 123157785346106) (lf 94569074278532) (lf 94569074278532)) (lf 17248526497) (lf 121510733373595)) (node (node (lf 1187857) (lf 3326221) (lf 1187857) (lf 1187857)) (lf 11611234469) (lf 972891882010476680) (lf 122610245099679)) (node (node (lf 118208171548823) (lf 12482723845) (lf 118208171548823) (lf 118208171548823)) (lf 270246767524986900) (lf 8781650092566125297862) (lf 495453140528414790)) (node (node (lf 10805813403) (lf 14362484822) (lf 10805813403) (lf 10805813403)) (lf 103916399583387) (lf 52232775720983) (lf 8389501005))) (node (node (node (lf 1122437) (lf 141303956185305) (lf 1122437) (lf 1122437)) (node (lf 127005338427555) (lf 126458199326806) (lf 127005338427555) (lf 127005338427555)) (lf 5570617411) (lf 51133398294557)) (node (node (lf 10134659219) (lf 3162407) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 120410282221763) (lf 141302345490653)) (node (node (lf 18143619751945) (lf 16643981317) (lf 18143619751945) (lf 18143619751945)) (lf 279253966913945638) (lf 8855446076609906966672) (lf 7584161895)) (node (node (lf 10805829787) (lf 98966247473176) (lf 10805829787) (lf 10805829787)) (lf 68723570810925) (lf 972895731106496662) (lf 7584211051))) (node (node (node (lf 630801) (lf 141304224653533) (lf 630801) (lf 630801)) (node (lf 3837174995301750308872) (lf 128658296356966) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 13758931139) (lf 121510733455565)) (node (node (lf 46732801155093) (lf 3162439) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849709) (lf 7315529805) (lf 9445746397715736690848)) (node (node (lf 7969714099905612644488) (lf 12482723847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136309) (lf 14430134467) (lf 59930565173323)) (node (node (lf 123705863954585) (lf 14362001448) (lf 123705863954585) (lf 123705863954585)) (lf 16980091037) (lf 136903762043093) (lf 1080995317913796814))) (node (node (node (lf 647185) (lf 17249018081) (lf 647185) (lf 647185)) (lf 129205167055019) (lf 15503909063) (lf 1826911)) (node (node (lf 7822230220957683957892) (lf 3252619) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12148170915) (lf 5436465227) (lf 15772442787)) (node (node (lf 120409073885339) (lf 16643981319) (lf 120409073885339) (lf 120409073885339)) (lf 12416622745) (lf 414379549934632980) (lf 1071986469458493610)) (node (node (lf 15235063971) (lf 131953475846196) (lf 15235063971) (lf 15235063971)) (lf 860289795624386718) (lf 136904298930329) (lf 141303419363561)))) (node (node (node (node (lf 1204359) (lf 6577340466) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (lf 855787295642878112) (lf 999920078253867210)) (node (node (lf 663569) (lf 3178773) (lf 663569) (lf 663569)) (lf 12685025453) (lf 1044953874766004360) (lf 1008928926440472734)) (node (node (lf 118209782145171) (lf 14362001413) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447603) (lf 12396644407632502292496) (lf 128108608643271)) (node (node (lf 10805813397) (lf 15033573472) (lf 10805813397) (lf 10805813397)) (lf 102816351084699) (lf 3468384250458863616022) (lf 132507057873069))) (node (node (node (lf 73735) (lf 140754200363192) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 138552827412566) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 13356277955) (lf 68725987057749)) (node (node (lf 10403111059) (lf 3260715) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 129206509461699) (lf 123710025179297)) (node (node (lf 3246879176145877762056) (lf 139271) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 105015777091735) (lf 5704933443) (lf 62129454243881)) (node (node (lf 10671579287) (lf 117657945423896) (lf 10671579287) (lf 10671579287)) (lf 12685107373) (lf 53332287348821) (lf 7449960551))) (node (node (node (lf 1286289) (lf 140754468831420) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 131957099724906) (lf 58827831877675) (lf 58827831877675)) (lf 954875284410613892) (lf 139103053766813)) (node (node (lf 86321931657363) (lf 3162443) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 14027432139) (lf 876643)) (node (node (lf 7969822190145161560200) (lf 14362001415) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638497305) (lf 8043744303020015894674) (lf 486447590205374506)) (node (node (lf 15100813465) (lf 15704342568) (lf 15100813465) (lf 15100813465)) (lf 1564735) (lf 123709622509721) (lf 1076488969238724782))) (node (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (lf 1053944579064430763) (lf 127008023109831) (lf 6510338135)) (node (node (lf 47830433718291) (lf 1089543) (lf 47830433718291) (lf 47830433718291)) (lf 12282388627) (lf 7449731143) (lf 7315677253)) (node (node (lf 120409073868947) (lf 10200743953) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 121510330785941) (lf 7584194667)) (node (node (lf 12013887651) (lf 116560447045686) (lf 12013887651) (lf 12013887651)) (lf 17248542909) (lf 51133398278219) (lf 141303419347177)))) (node (node (node (node (lf 1597587) (lf 15168323762) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 123159530176596) (lf 30239724216359) (lf 30239724216359)) (lf 1153025970560958624) (lf 999919527894007962)) (node (node (lf 1712273) (lf 3211543) (lf 1712273) (lf 1712273)) (lf 15906349229) (lf 58829174300739) (lf 53332690051105)) (node (node (lf 7896026202252887867526) (lf 15033171973) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103916265447573) (lf 132505178595533) (lf 131407143526599)) (node (node (lf 14832345237) (lf 15704662122) (lf 14832345237) (lf 14832345237)) (lf 846779546229620890) (lf 423386199232135190) (lf 139104396091565))) (node (node (node (lf 1122439) (lf 1153058409375531192) (lf 1122439) (lf 1122439)) (node (lf 31339370061863) (lf 131956025983066) (lf 31339370061863) (lf 31339370061863)) (lf 13624729795) (lf 68725718556749)) (node (node (lf 14161240211) (lf 3211577) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 1053955576194228418) (lf 141302345474265)) (node (node (lf 88520954929289) (lf 10200743943) (lf 88520954929289) (lf 88520954929289)) (lf 855785096552530086) (lf 5839151123) (lf 8121032745)) (node (node (lf 14966579351) (lf 128653061865496) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 53332287348761) (lf 7449927727))) (node (node (node (lf 1417349) (lf 141304224751857) (lf 1417349) (lf 1417349)) (node (lf 10994736881380318609451) (lf 138554572243056) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 56630687948871) (lf 139103322218701)) (node (node (lf 117110136283283) (lf 3342667) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 14027432133) (lf 6913024067)) (node (node (lf 50031738740763) (lf 15033171975) (lf 50031738740763) (lf 50031738740763)) (lf 11511308765289750364184) (lf 51132995625029) (lf 130307900334251)) (node (node (lf 2885984291) (lf 100067638165556) (lf 2885984291) (lf 2885984291)) (lf 4228309023) (lf 15101272277) (lf 4169459615997977296944))) (node (node (node (lf 1695889) (lf 3260675) (lf 1695889) (lf 1695889)) (lf 3020251173) (lf 15638143175) (lf 6376054863)) (node (node (lf 47830836371475) (lf 10200743941) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 14966989007) (lf 7315431461)) (node (node (lf 2214830107) (lf 12080021521) (lf 2214830107) (lf 2214830107)) (lf 279256166205636650) (lf 121510330671253) (lf 8389501035)) (node (node (lf 29139809902627) (lf 126456051843126) (lf 29139809902627) (lf 29139809902627)) (lf 12819243169) (lf 423388948615217178) (lf 141303419314385)))) (node (node (node (node (lf 73733) (lf 8121024568) (lf 73733) (lf 73733)) (node (lf 56628540203047) (lf 136353669906516) (lf 56628540203047) (lf 56628540203047)) (lf 5033730115) (lf 68725987057755)) (node (node (lf 3422724115) (lf 3277083) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 12175328513094859710530) (lf 436900846807679008)) (node (node (lf 18143619768341) (lf 15704342533) (lf 18143619768341) (lf 18143619768341)) (lf 828761849185206420) (lf 15101206733) (lf 1044962122311188646)) (node (node (lf 2214846487) (lf 16644186232) (lf 2214846487) (lf 2214846487)) (lf 33539064504349) (lf 122609976631447) (lf 1135037413930401964))) (node (node (node (lf 9739988966106397196292) (lf 8389492796) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2066251531580122365960) (lf 128657893703776) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 46734412128323) (lf 123709890978005)) (node (node (lf 46730922074131) (lf 3178821) (lf 46730922074131) (lf 46730922074131)) (lf 62125695688745) (lf 6241755211) (lf 9445746397716005191888)) (node (node (lf 88520954912905) (lf 12080021511) (lf 88520954912905) (lf 88520954912905)) (lf 855784546461073558) (lf 14698586323) (lf 16712016103)) (node (node (lf 53328528793625) (lf 12080021544) (lf 53328528793625) (lf 53328528793625)) (lf 12685058221) (lf 66526426865689) (lf 132507192058063))) (node (node (node (lf 1679533) (lf 17249050865) (lf 1679533) (lf 1679533)) (lf 129204227498147) (lf 14430036163) (lf 8265136760400524181660)) (node (node (lf 117110136348821) (lf 3277149) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 15906480325) (lf 15772475619)) (node (node (lf 87421711769747) (lf 15704342535) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297269) (lf 51133264076821) (lf 131407411765419)) (node (node (lf 3615787041520735256611) (lf 119858847760436) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12819292335) (lf 14564368537) (lf 132507192107241))) (node (node (node (lf 1433759) (lf 3195149) (lf 1433759) (lf 1433759)) (lf 7315234853) (lf 15637979273) (lf 123710025195679)) (node (node (lf 84023517438318590189256710) (lf 12080021509) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538661834773) (lf 16040714443) (lf 59380205125668)) (node (node (lf 2214830101) (lf 12483436602) (lf 2214830101) (lf 2214830101)) (lf 105016045559979) (lf 972894631594852500) (lf 7584194637)) (node (node (lf 3020234789) (lf 138550679928886) (lf 3020234789) (lf 3020234789)) (lf 12685090977) (lf 122610379350219) (lf 9445818464107210014896))))))
set_option maxRecDepth 524288 in
private def p2473645 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e6600c846d0e361c7c3e0822c972f13742274b958f8220125c9c093012e261c4c785cd0d8d2e463938a26971f2e2c3cb8795152201845c6c3c710a12e2e426884f078a2a425c4c1a9036a1052548c64f15212e1e0e7814c970b17943634b8387860c725c0c4650e352c3e2e48b0e96ff1a0435f4b57832613845ab4b71900e0ab43fe4b6f83c20c6a5b6c68108c616a25b4c46516b31efc38d4b5584520cea5a6c6cb041e1c725a5c36b105d2cfe1a08830965f18bc41e4b09924e2c241a08b3f024a23dc58fc5e910652c2e2f488309613249c09288f70bd22c2c4818b09165e23fc011802110662c7c0758b4b06752c2e5978b0a967f1c9439f8b549613049447b8b2f11fe008c01083651612240a59dc5e9106d2cbe09288f706d603ac2f4883311f62cbc39f8b4d167e240a596c36b10611c361a98820824b1c34493812506aa23ea092c70d024a249a590c02500422c82573c2e5075a0c6a092c12510411c36075870d01ea240c5738125165a2dc259cc3a106f12cb659c8b2d16752ce659c8b6e96ab2bdc48d4b39868220cc4768b27159a0b8c15a83ef0636078439f822e95cf03ac38680f512062ce447f836316622b9c4834b398e1a03d448180eb024a2ce41b1811d16d92d4e29986690be92ce64818b551056216c598892b120e2d4c47f8acd041e2ce25aac90310b60d8c4958b31120e2d4c47f8b2f10652d4e0118ac8969f204c3b24b2f8e4a008c00f8acd041e2cba5a4c16f0c2d2c562a28b588e1b243c075870d0ba20d04419811d0e7e23ec1a4834f12062c5447f470d921e1744386882d0e7e2d9448d88fb1206086c5a7470d921e1744487812501d60094010886710b6245c4958b5510ca248c55e853d0b4e140422884670e1a246a5a1c35f106504965b48124968305bc1cc4ae98e62207a571c3c310a104965718927121e03ac2df890b024a2b442338b4895c7243c09285ad01d62b8c5b289030b5a03ac0928ae316862d3a571c5ad10ce21945a989171246242c5718ad108c6246c228870d8f522ba44818b410e1a1cbc47d4ae986c62ba44198b4b8e4a083c5a54b0b961623fa5bec76d107d2dee3ca880696f31e545ab4b778f522dd6366870696e71b343854b71868204745b68b6f91fe0d3c47d4b6d85c62b345938b5d07be20bc5b6873f12352db6476801d0e0608bc00a81e106360c7c1e085dd01c52dae36687a90e4e1c22598c3d916612da607a89030b5a16e42db8927122e2d9e4338b6586c620c25b1c4670e352d8615a808496bf1cec4164b5d86be20c25adc36910612d6633d85a496872d0c49385bf1682242a5abc79700c12d06568846716812d56590890a96a716fc2de891710ce249a5a8c74110592d3e4168b4d8e4a2d2e011801f165d2d2648d881f0e6223ea571c5bd15c52d1e2268578968b0b641934b43841e2b2c5a0489991d222625a0c91b043623ea59fc21b123504be010801f025d226e475889a967b0bac1d98392967717744854b3986c6008c00f8b2d121623ec1228b378e4a17744194b3589661852599c3b907252cc61758338965f091447d4b2d804a00845944b2b8bc620c2594c52b0ad12c9e171835f06712c9634284b10c2d2c8e22f85a6964318bc2b64b1f859e0c2258ec65b10992c6e2e68b1990ce20b258bc5c710652c561b188ed003a0b8c5668b07056a08bc00a81e106360c7c1e083ef01c62c4e2e3883095a700940108ad296230da44174b0f8a7a169a586c5d110592c2e011802116130b441844b0785c60d6c19c4b058d0e16aa581c4b30c2d2c061e2806095ff216c4184afd8ba220ca57dc6d515f31ebc3834af78d9a009401186fc95eb187c4204af38d9a1bf2578c2ef05da006a577c85b15db0d8c4174aeb85a60c22574c8f111da0d8c19e83e107be0212573c2d315cb008c010830895c7242c570c46715a12b7e2ee882c95bb11442c64adb86d2232e432882e911b223447388ca95b31b544074ad786b62b3a56ac4510e0d2b4e296856895a314f42e285a6959f0f0c20c4acd85c60d7c19d4acb88ce1cfc2e8871f1022169a457c8e5115d2b2616983a106092b1e168834306112b1636686fa9587066433084d309c21da2560c3bf00c12afe296880e9557134c5554abd8a7a171c2d24abb853a094a55cc8cf11d222fa557c503155d2ade134876a956b1b3c3b7874c95671ee43b54ab18d9e1ddc3a54aaf85720212556c6e300352aae26a884c955320541c28610954f09641ca4aa581f603e45504aa39366031c4f04aa1843a087c539ca73000d2a7e05d8566953b0e4c0dc8610953705bc3084a9988821be254bc0f506512a5610d832695271b7c40b487390e60304438800694fb001c1018a7c952319340304a8f877a1e42546c2f105e6006a545c7650ed60a5c26a80609117222c43fc04d10e621fa544c7a50e112a1e43780c1150b21b40034a838dca12cc3b44a818dca1b9c00d4a7f800e29f6026886d11d221f253dc8e910d91e463c9879100c129e617283ad072529de23385a294eb12b421d4a7380e221c4475888a94e3222c0384a6f886a10c43b14a6d8212169a535c72d103d29a6399881e94cf296c4104a6581ba15fa531c72d1039298650c872d1439297e52e8a4b0e4e295252ec7290e66292252dca5b14ba284c2da8a1694bb16ec2d88a2494b7287c51685af1485) (q (ReplayFast.packedGroup 6 0x30e4351898f00a6013c32f85450bfe2fa44be898315aa267c2dd8c578e66207256ac7d1012e024403b807500a623d42e88c5113261f343d48c57132e1c9c3668c59089e2b542434c5980ea014400c86e50ed6205c175826a98af1ea436a8c570e4a1c244ba876f17c2303262bc0970122123422887070e5e25d25f4cbe9130531563b686f89897119c4c9488d911a01c25f4cc4b132631544cf85bb08ce025c048881d10421c941a68be9091931566258c539326314604b8091189f119c39f85d10919312e3d48c4b189a267c6128afc989b16ec5314c4b86821ea4535899f184a174442d882c9877031c1844c258e4a25d460ac6cd16bb086c38446a3983a260c30c86a30d4e19ec4c5852d1876267c418882d1886264c5ae8979182a264c3668725184a25f4623c2d1101d30963d4809701220d944b880c70ad630943834b5d96ba25f44ba821b0e4a1b3460a87a90e11310e39f882c9877260c60e867b131614b461d89790d46310c4be8347188e207a624c78b0f9d311e04b80910e4a12342338993188b1cc44ba4c438c3231044b885bf178131060498091187f04241b0814c904716fc4114c3d812602441a08353187930ee60e867b1316260c35386a3187218642968c41187e30ea620c09501260d045674c3f812e024c048881f0e4a123424785a1087a051c05d856a987b25c4084814c987720842df897095af02540498ad698733074029804f0cca19ec3314c1d80ee01cc34786a3183930de0bf869a985b17a44c18987131e16bc2958971178a25e41718c2c986b005400b86e8982f1c9460b4c31843625d2613c439086a1222556c93511ea1b845564c1d9306261c613899f183a18646188971130e16c4619cbbd104130c62d880930122051c617c0bb1805309e03b8073184e1a9c3474c27984e20c2616cbb912f930ae1cd8840984f30744c389830cce18640498091009e23d460f86a7184e30ac4b8814701ce005c4168097012201dc49a805311ea113c39f8471090d30ae6138979185316cc5e14af384022bca613c52b16ba0dac4be8971184703d46114c25887a30862288486983f01dc039868e983b01dc039868f01d6260c4c3852b0cce307460f899e983b260c33386a7183a03ac4c3852b184225c4611c5b30b2130860498091009e23d4610810106ca039c0a74c218126024403989350236029c1b6814e983b024c0488073126a3074610899f16ba04641b5814e984303ac60d8986983f16c42c84c1d81d6261c0398935014e046c5ae899f183716c460cc52b0b212ee607a8590810f265c60b80870d9e30344cd8bb90df5305e0438997181a30563a0899a982714ac2b24c1183ce205a607c54d02e12eee5dd858c981b1b3c3b786fa98170d8c4be4bb98eee2ee442b89a298132fc440e4c07891210f42b44c058cde1a62601c52b0acd30060df869e97ff08a43914bfd84521c7a5fbc09701222fda5fdc5dd133d2fe6321885097ef1c942444bf58c36159a5f9c4b70c2d2fc639b897497db14ac317856697cf03d44b84be385b20ca25f0c2330fa92f7e1af82e306352f66394881c92630f3c1e88415076625fa478c725103921f61ad841890df0d0441040bf8e6e2072043c0bf133e16b44ba873717da021a436c5351509021e04380bf133e2f9c2c289750e6e08044bc81f50b5a21b4049809100e624d406e831f028a0ba4171811a810f02fc4cf8be712ea1cdc100897903f207fc4cb85ad13062f84043898f0bca21b65ec8970810f1b3c4c1852b17b616140fa85ad0d2617ac04385650ace1bdc05d831f06422f7c1cd88431345021e367852b17b616b449888f1010e18bc31889a3009a21f4437886d17be2f8c18d84410772001c4bf82e1101d2f7e0a1835d06422f7c4be4be797ce261a5f7c76d10a52fb61a0882297d7086c3854be797ce2fa62e9897097cf25d405f899f0e6e16b45ec4be585ce0ba400d4be18d9e1de422186f897b30d5441240bf92ea08044bc81f5017e2f845ec85d1130d2f662d6899717b22f8e367852b17b615a405d831e97c30d7c4be85dd0ba2260c4c3852b17c12ee604b80950eda1dbc5dc4be1932e1b3c2d6856917b602ec190839b17ba25fc1dc89a3018b1ddc41f40bf92ea08044bc81f903fe07d44cb86cf0b5a24c44788087009e23d42e889870bba178c2f48983131e25c422184410a5602fc2b38631009a21f4437886d000e02640718bdb063e0d7c4be82dd101d02fe49888f1010e02fc0628a7e97bf0ee44bf8bdd85b2203a5edc2cf101d2f662ee898297af11442444bd58b5a20825e9c6cf0ede1ccc37c487191d621c2445c88b00e12f4607a832a8187030c1834b29818e2ca25e7c7af132d2f363d78708979714ac337858c979321f40264bc79002266a5e2c5ad0ba217a44c38971178714ac5e0c0c70acd2efe2d6881c977b0d544ba4bbb88a210f42444a8590de2a125dcc80713352ede0638306964b15145924bb5849e09442fa85f302a6056424d849314fd2ece3678bb18eee1be2467c8e9119d2ebe21884d1089d2eb60f08331063d2eae29f8610963b217c5d58b010f2a2c725d5c851109e19745bc4ba98d9a1b3c52587b914a12e9e184830b174b0d041cd8418974702c40894b01878e2c025d0c2270e3d2e7e3e082270e392e760e686590d852d662378b589737138403086590f3d) (ReplayFast.packedGroup 6 0x25c04a807500a223d449a807700a6316c0818817155a2a043cf87cf191a324c5e34c5b92fa25e416885450b4a03ac039893512e2044c1a280af065201dc0298c5a97d72fec35b899f0d46261c567861917d5316e1e783d118b625fa5f5c5450b462fac4be4c6390ca2d6a62dcc950732205c3b0861697d7268c228836917d620ca5c9c6a30d6e267c4d180970126013c02986190cca32b43634acf8d6e267c3518acf0d26219c5c94acf930e1adc4cf8bfb0a8a1a8c02780530cca171c56785a2988b1b343958c62959f171c1b1883110ca31f4628899b08a22ddc4c946b7930e1a8c0278053159e1adc669881d18b619946228993195317146544c5b8d46025c0498c5d18b63356434899a99a72fec2a286a30b5a169408489710b8216fc667c98f0c7e260a35bc6b7199e302a35bc6b712fa1a8c04b8093009e014c620834d0cca25c42e786c6999f268c30c8c5b13361adc41e8097012a1db440187b90eee265a62ec5cb0d8d1ade4be8bfb0a8a1a8c027805318ba334c66786650d6e29da667c6a3199e2082669c97d18ba302a668c6d50f5e2d7262ecc5b1336013c0298c4110d21992605c993188a207a56bc0d706392b3e5fd8643131e19244c185bb130e316c4cd809501262b5c4be882106820d1c4bc885f159d2b5e5fd898718b6266c2a286a315ae16ac2d28c0b08da2bc440b870f8e1e1c5c62e4c0b98b6266c66884771815334662d885f13352b5e4c38c5b133604244b8885f17f6190c4c78649130616ec56b882097e7005c0578bf2999f16b46544c5b98b616b462b4ccd8ec20e62665c7a90f4e264c36f899699930f441944cc780e6013c662c0b502e12bc647a893515e13306039804f05d60bbc0b84cb585c6205a62dcbfb0a8a1a8c6258c5b0b4a04244b88cb5130616fc40e4cb597f618fc4c785c11039321e175881698b7312c4be881f069625d2624cbfb0c8619244c78c5f13052fee35180970126013c0298bfb1892197c33188610d8d31265fd86a3190e194c4c78c49133e316c4cd87331982264c36687a9196933066548cbd130d316e5fd86a318b633046548986998708041844cc198b61cf4624899f190e194c4c785b5131619a42998bfb012e024465fc58d08a2123265dc097012224d403b848d091e11242384c5b9976316a65ec5b5103932ee42f8c8698b731244cf89930d9a1ca46438653131e2fec3518c5b196b1c1c40e84510b6a328c4c34c5b812e02543d187af10061e2c4cb4c49990e32d45fd86a31975302e04b809500ea01dc62e8c49100d24c604a8093079e24c46058416979f025c04a87a31006316c3c58bcf132532ee650897910620d041b1897d05a224c41948be701d62af44c34931812a024c4984cb98a6632de366880e996b216c6434cb38e4e2dda658c73f1065321e5fd86a3012e024c02780530c32268c33086c710d2321a657c097012a1db43bb88010f72265a656c863190d32ae3d48706995314f453b4c3d988230f44be4ca787de0c6a625c09701221c943968c4b091932962d88c56994714f42d14c99887a15925fdcbfb1932178c4cf4ca1812a024c1b48ace8a9f005400c854e993f1b3c37d4c9d86522a941934c998b5a20845fd86b71932326e56b85e512e12b5e1a6835312fa2b5c4bc4c9986822fec35b86191906268a5fdc98b009e014c32f8bfb0ae217144c7866b0b5a261c29980970122163422888f10911325e1e88be2992718646494c95802e05bc5f94c93932e323e3b8883c991302ec1834c7f902a12cc541838f0c2d31ce0fa86fa98d714cc5dc4be786820db45f3832894f725c406e8367029d210e0038a7b11411a8e42186a300ee01cc347863f0d21210e3518c8918d6210c589899e98d7322463589a30d4618641a08c8f133e31fc639899a98ff31fc648c725103d31fe04b809518fd2fae392883d0efa266c39d897513261b345f54c8f8b8e20b4646c741190d322e0398935026a029c0894c8998d61864421899f10ca268c643c83d0efa266a642c7cd0ec53206172839298fb21944cd89750e5e314a421c84312fa1a8c6208bf1103d3106049809106820d1c1a6897912e2172406e814e908731ac4d186a30a7a186404b8095012601dc03a893511ea210c4cf8c7d133632041a08c83188220743928841107a0e6c3b6840f10020f644bf83a112f20b8c18e881701ae2ab454087ce990702540498c2b0831320663e899b18d6268c421899f0c32025c04a8821103e1c946208c7f900e1db441e4c418b5a210c4cf86a7131e31042e0897098fb31ac4d1861918e131ee4bf8c798742210263bc739103d31d61a08c73903e1ce44ba4c718efa20f2421cc6b13461a8c29e8619126a23d42e38363106620c43a0899b18e20b8c40b8c7307360fbc593810f1502265c3b8884298e71c9449a88f5063a0c6c06b81f5150230344cb4c7193460254049897910820e6c1d0840f07b225fa637c363106531b6049809102120d940a64c6b8d4601dc03986490ca61a32634c2eb0721319e3b6884e983b02ec60e4c6581ae0c8261cc109161d307621e857e97d330d440b4ad584022b12351cc39183a260c351898f15aa2fa44cd4c6384021bf2630c75d0731317e2dd881c98bb025c04a8805108e200262dc097012a215c39d880497d32fa44cf8c5990ae30263a08b0c97d316ec6044ad5983a))) (q (ReplayFast.packedGroup 6 0x22464758890910f23a4455488391d2229a026c88700992206440804c90f3220c026400790f2001a43bc877000d21d643a80069a971cc44e84ab78dce2ada5ccc01317312a960188aa4954300cc5504d4994ce290a5abc09316ad02de05a80b697e715345f94c958a9a32525c7c85f171d2ab62ee8aac975b0bb45d64cad85da32b25f3c36117cd2cce1728b3295ab1cac56a4b9f8dc62e7a5d0c6e317412e764308b9c81ff00c407f4ab38dbe2aca0e1c08b0385033601080cc8587023416140fd806203f2110c0330441088e019822288b300d422c445b806a116a222c0250889143e047850e807f007c01f4511811e1442065c0210195082e143820a9a8f216c67f4d4586d22b9a650c85b194131b62ea8c6c972f00b45cb4ba380722e8a238c03d08e1149e04b852681c300a407040e580520392071c02901c5039e01480e6859b02541664041806e010255dc2751575074604981d0955f00f455741138072044a08ac0390229046601c8118822f00e408b422d807608b208dc039023503a601480e8841b00ac1064231807608c2117c03b045d113e016844e840f00ac103420980560822670c09319c12bc62688af0975f00b45d74d438b6a20826a0c4b10ed134fe1d98bf89a7b073c3644d3b8f16213a69cc5c1104934de25886df0f861d8a69acbb9135934ce25885069a630d1454b4d2f88ce172c2424d2d8b821c32695c187082534a62dc88209a4f096415d4d258b822082691c18d072534860d983929a3f14cc5094b57909e2d5c4284d1d8f1a1e3c0304d1b8f22213a444c261072101c644480709a3312943b14d17851609b268ac6351a270ea44204d1183060c1a442c04d11c62212687c6751a1b14cc2c64d0b8c3e2852684c7ff09b6201267dc2d101ea33ea683c61f191d34160e6841490e321c40034d038682207a5a7cb4f0721340602684451102230e47388c285430a8414f8326918323ac4604cff8766213a105c1e3041533f60f581e9072133ee1a2832a99f3187c41e4cf781ea26b267ac771107d33ce1cd883e99e30a1c1c84cef843a1b643844ced8a3e1b02675c269072133a626d848699cf0d1c40f4ce588be168a671c545102d33762288cdc99c3069c0c381d099bf07240b681ba99bb14242434cdb8efa20fa66cc8090e11335e257843a97d314cc50a4a8b90d21494402479b87320e440c58a8a8f331e6402f879a816f02dc5f448c791d2231a669c6fb0e021b442224cc185b20f441bc4cad84520cfa649c05d00b61e72646c53f0c9221445d58c7d8c1e0a5c0c58aab00c131ee232871e98b706d40dc8abc97fb1b8c5fe4c498cba196c0304c2d8cae1964030466d8cda1a7c274858c984310041f78336982f16bc6094bf78e52207a5f5c31f063606540714be787c2041419c4b6180762d825f2c029005a15fa5ebc2d305a227b25e3c53d0b8e15f25e2c96901092eee0da85aa96ef1b343678a46911323a44444af1886212da56ec5dd14712b3e014802d0b01265e02786b70b0a2fec04b80910c32190c324898f14b6260c29589970e4a19bc5dd8564932f013c624899e810f0b4c182404f932e1adc5fd804f0c92190c4c78619130614ac2d7866f0b1a32640434997809e2fec32489830c32265c5e28978932f1adc0278bfb0c92260c321898f0cde186429585af012602442b385910d360da405d811f01d605144b84051823e300a027c04f0bba265c4cd86b700a2013c2c28aad8e8232ea546c7771079265e35b80511326268c0278aad0b0a265c366877d151a021c21e86f8951b01444c986b7009e2ab42c28b77132f1c9465d4087812e0244610405385c60c72027c9a30d46025c049804f00a6199404385e30d8d021e30c8cac80a32fec028808711ea1924029854b089e265c4c786b7130616bc295873f0cde025c0488bd70b19021e5fd80510c92265c4c7873f010e1b7c35b85850d46186440b8a8d0966185c6638c7f108e20b43378c2c951b260c47a8053089e2a344bc809701222f142474a8d91ea24d45f24051932e1cfc04386df17f61adc351804f11ea24d402986650a7e205c1678051151a2bc44bf897d0bba20cc1e88be680a31b7c02880530966185c663838f18fe2acc3d049978e7e2fec04b809111ea014c31f85e3091a123c230844e8e1f0e3c40b40878e7e021c4168865132e021c38789a313361dc4540c61910791c3e35b8bfb012e02443218649131e260c29585af0cde32fa043cbfb012e024447a8053010e1b8460b8aad0c92113c540870f09112ab60298aac810f014c0438aad809e178c2ee8664810f1adc2c28bfb11ea014c30c86430c92263c043866f185a205c2a5844f17ee2fec321898f0d6e19bc32489830a5616b456e4a81933625d439a80868d6f261c35b899f0ba22fec4c385450d461adc4cf85a308a2169447a8935178e043c5f588170d962a044cb8aad159e264c41687af0e4a1c1a567c6b7133e216c5674beb99822fac5784bc797f61adc4cf8acf0c922f1c4c14beb886e185a5e3c97d10b63284418897906da25c44ba8b93818e08045634acf959e1adc4cf8987009e014c2e385cd0cc92b3e56789a30c322e4c5f58979178e31ec5fd86a3130e15142d285a3012a024c47a8935151a10dc21786170afe0e141c58c8b081d2f1e30c8bfb0d6e267c4d18acf0d46261c2a285a517d6) (q (ReplayFast.packedGroup 6 0x14cc169880f1c3e080436986d10a66206470c86210c3a16342c88e07006a2c246e98e129c571784714c3651061384e3678e151c25389e1b183389c4b25e448086cf1c4737ec4f24e2182b229fa70fc8fd12ea1b3c70ecdfb139d386e1a083069c331b4c36886cd0a6616342c885f50be62c240ac8dea9ba70d3c0778dd3010d385e1ce88809c2b17846f74e13936e25c447c8dfa9c23224c4404e0f93fe38361b189549c1706f420b4e098bba310a446c88d08b5381e047808b0d3d38165228919131e27841698e039bf628fc700c6cf101d37fe1b18dfd8bba20c26fdcde30cba196c6fcc7911602213a6fbc98b0026003c00888e29bc30b4c4074ddb948a272c1008dda8dd71bac6e48de1140e2804483894713b22814501861b0a5a16bc2b28c030bea17cc22080c9018216342c88de50342203c0ad82d510ea22726f6c19f014605dc0ad4de19b9237844ed89bf13c223fc49f897713be277430d852d0b5e15942fa85f3088611040a981590b1a13ac6f2880f05be21d46f588d111021cac24f877b1289379636686d31bd537861698dc91bc2285c5098a211bca16b42db8def1359379650a8533121624344c1880f0d9a1b4436986cf1436378c30c85f50be605646f64de3909a21441e387909bc30b4c6f0852d1bca272c4b988fb1276271c30d85af101e159436686f3139a378c6ef4de59bca16b46fb8a250b7a37bc4d74df78b5a16cc2d789b31bdf0db44184de5840214b46e48de51bde29146edc98d122e255c169880f0d9a1b443698a3d1bb6378e1a08de29bb70b4c1848087019203041cd839d10ea214444086191bb537d636986d10d9a00d460180c11bd137ce0e18df190f222926f7c61b0a5a0b4c4078ad3180617cc36686d10da603046f6cdeb0b1922ae0e1849f115622926f5c03509d637a622d8de7800e23326f2c2010a5a28944a78985121e0b4c4078ddf0d9a0d045138de38e7e20ba6f0ca311392288c6f08341069e2c2c4d84de18a5608042d7898912a6244c6efc2d3101e0c2404386d10da60324060839d150a2f246eec62d1bb7110c2b24dd9893e375e43a88d09bab285c50a866914251bae6e486ea9ba70e7453f46eb94b61bac50f89271486259c51c8a0f13d2186c29682d3101e159c36886d30bea1a6c04e8179018e2a140ab88a103851bae3758dd1940e28046e789c28dd720846e889cb138a26fc4e389c905a614cc30d880f0aca1bac40e4dd186a2276c4f08dcf8e6e317a6e6c5330b21372e6e5834b06a2275a6e5c9bf068e27026e4cdc9146219d45124dc98cd619bc5114dc784b61d9a6e2ca430c3e28e26e1c4f70a0212326e0cd990872169a3cdc2690f3536fe410881f0e6e36f64e58dbb8b6a271a6dcc9271486259c4ce8a5513761a6c34c81c1037e36de286850b111536d606f83c1063936ce07a85949b6336c44e08355135136c61a6834b134936be21886149b5b1ddc4fc4dab835a07426d4c2b3056e07ca6d3c2270e4536961348d1d0ec9368e68e87629b43020c27e8d9f8ed625341354d9d8e7a1c6a6cdc50109fa10ea6ccc03d0072169a6cbc74315c21b8437180389b2b14042384bcd8daa2f326c9ca3f0c3e28d26c8c1b302e1363e37186e11b052ec65bb8bb09b1b1b3c37c4d8b8efa1ddc5274d898a0a1f346c3c07f0d1d36160158029063d1a2e37382e7102d1a2634580810d11360e03e80790d1d36063f387ef0ec535fe2a086e5102d35f60db81149af711342434d5d8892121a6aacd5d1aa935e60db811a9aef1b8438d4d7585ce205c0f3831a9ae70c7419182e7040d35c62bf857d09ba19840c98d6f88fe053a6b6c1710c2905d606d857d0336150c0ba4d638efa358a6aecd5d144a16e44d94d618dca1b9c00d49499292358441e4d6b9ad219842bc4d698afe065c2bc4d6785d2150c40b4d65821e0ce26b1cc711ac320fc1d089e10c3e277a6afc2850ec935762da85c1135d356e06e81489ab324cc2da893c92db10c4225896c92bb0054174895c9aaf1c7423b87229aab290c51685b71375354e4f089dd0b6a27a26a8c2f5007200ec19e4d4f80ba05c26a6c02b00520c8a5ccc03d00761c8a59ec58b065525b63b1894d0f4125a61008ac892cb1c9c4e649618a7e15fc2be84dd0bfe192c4a6806092bb035c4acc31f063a0a4c1034949929220f24aac5dd196125461008304929b1d8c145876a9293281c30f8a04928b07fc56249418dc22e6200dc925003524f64888948927324344a24935920a2502496c92d127924ce48c8938924324a449a48f5924224ca476c90111d923ae47c88ea91d3247447448e791fa239a472c90911c9238e48a88e291ab0f6459e48d391ea235245ec8f311a500de01380368417007445e40858056082a020c027008100fe044802f007d004e009808480230044042400f801e021200dc965003525264a8801a928b253400d4941928a006a49ec96d003524e64ac801a926b25a400d493392c2006a476c941003523ae49c801a91d3257400d48e7927a006a472c9490035238e4aa801a91ab24d400d48d39266006a03dc07b003501e603c801a807b00f400d403b8076006a01bc037003522f6476801a80fb01f400d40398072006a026c8bd0099001e45e80069173238c46a487991ca21e243bc8e510ed22ae47288d290eb239c43a48a791ce22e2449c8e71125) (ReplayFast.packedGroup 6 0x49c333866f145e171c55e883101d60b4c1b18cc913fd376652b87a91499049e51089d5024e13161a1834f13fe38ac4de412793aa28846ec820105a6021c184839b073e0e7426281bd024e0f3c1e8841306c627fa6ecc5ad11c32d944ff8c431c6e2932093c0bb13aa06f409389bd0bc20db42bf8d6f106d131649589a10d361a7c262863d809a238431e412785a606f4093811f065227fc57683630e4a106415e824684e309c4646cc8d138931f6428884d18fa1842646c90d130608045c78a1d0e6a303450d89319bc619343278df884e30b4c1b7864910a223641388930983f13f457849318c9221441cd8c1f175624c40a8837891b31924428884d052e14fc5678c8d06ea06540308aab0c2a1bae0548d9086eb14fc32482838bba15f2138c39b0b8e2f1c41880bb1c350946128827113b626fc4f082831b9e27a2141c9e113b60dd44ed89e10506277a1bac5ad0b7a20c41b689a6850719ac4bb893f11fe1bac17082df0c3614b42b285f50be61a64220844306ea054c1b984e7150a23645e4851103fe1e0416082828dd719ac49f88ff0c3614b440785650da21b4c36785f50be61a64221815909ce3762138c2710dd639ce5218e719caa272a736c43d0ad5376e3dc871a8dd709441388a17146214b44e586eb1cda376a737c5ad188539b61a0834f106217544d94ddb93960b4c1008ddb0b5a20c41b68c3b136539861008dde98cf186c2968af884e3094437582711cc2319a735c6310c5a21fa720c2d31c8139a61a88e678b762082732c3091cc720242ad86fc9cc339541384e5985de205a633cc67144228ec335861b0a5a24ac4b582d31cb1396e2d385a508da11a4346807f045d319e1698c67143e249c4b38a390a5a186c3358e59901e2be4729c5f50be6054c724c15902ae10b436786d310e2001c45188d703861a7425d84e7093d38e62978531150938be2ea8dee9c47210c0e14c6798ce0d042e8883098cf0804043839b1c46319c3928b0c9c47174436682d3061220c471180c706da310c4da4e2398862862633cc670df509c64e289c90a5a186c335827113a616ec2b388210e1a1a6c05d83411b9626940de85d3178304240a442719392271430d852d04e220c41b689a515f316f45e042718b5a17542b380c7134909463758251148a272c4f082711caa290a138c98f1232171c418899104e237ec51f42718e4a0d042e382d31396080429e86cf183909463758251120225e44f58e23137e14f4367827113d21cdc40f881d1b960d542d689a70212169c570845115f2278a70ec53b10e909c629e85c710620d041b189d705b20f441948b4501d6086c2d3846713c5094637582511c3a395471787250e6a396c4c882709c5f38e47178a591c922932717ce131c5e39262e38c429c7338dc71c8a5913fe171c5b24e399c261b3410082d30a7a171c72c88309c3b094470e89d484a31bac12889751c721c944c889d30e5227342e28ca915c239240db86e10dc61a3472988e69c7338e44e985c71062398462189cc9cc30d042e386cf05a614f43d7870708a2169c0758cc906c6270271cc6cf0a7a38e44e68e5d103a397e2e089a502122b8272ecdcb103d38e63d7881d0b5a17044d28707103e11445368dca84a31bac1288e390e4a1cdc72dc99114b138e61008c0d14ae391c52c85c716be20c452683631c7139661a08c1c84a33954128872513221cd413849918b8e20b2138c53d0b8a2f9413847799322256c44542519caa080460686cf05a6203c37e84210ef20c2405082508ef30d04589892904e3267c58e8a5484a3080436786fd004a1bec3bd87790eda1d14169853d06de307404385c70b920e6c1cf8929133e259c4ce8a5510aa220432e8c4910ea0b2c0e9825103be0824109829913fa09c403f83df03a2105272bc737103d395639b8e469ca7370c08180409ca3080460ec6fd183a0c22727c53d0b92393608485a49c9714e44074e4999522b845b18505036e1a32723c351103d39161b08e4382120ce2720c39d03fa0c1271fc03305a62b9410a823310ea021c1cf88809c7b203c2f985f515b21b5c25d84e702a6127c71dc8cf179138e64ff8e3787a20d0c71ac21b168938ce1b688369c630d0c54a4e2f923a264c6fd8a469c331ce440e498b86a22082375c36f0dd6262c70c89eb14b2374c4ea4e199c3228b44e38dd313b9386670c89bf13d2354c05f4e199c3238944e48dd3147138b61ea83d3111538961698e1f8a66203a70cc6cf1c3238764ba88fd1c3938663678dd31c2724a44cf8dfb14a1374e1a88dbe931715446e4898b122228bc4e3890f130e26144a78a2313ba289410082d31bf628a4367880f0a7614e46ff89f107a20d0c1938329010e0c24109839f073a21d45428881111e1874066811f02461a6a4c5c5511ba6244c4a989151392262c4ef8a3b04020b4c6fd8a350d9e203c29a85371c2627cc1e88343064e0ca40438309042603d41cf80cd10ee2252709c81906c62b744184e038e7620ba6e9c5331ba616b470189eb05a6310c702ccb71499380e2d685331c0627842db89a71886278c3668e2917ba275a701c5331c0616dc1698e13101d380e1698919131e380a6e9c5331032381470f89eb12d6268449589d505a6080440785910da21b4c70c86210c3a374c70a89bc9c3f14cc70f8e25101e0b646ff89d69c3f)))) (q (q (ReplayFast.packedGroup 6 0x1db44f389e50f4e1f541198b4516d6275c74989e29d1f27943d389e69c1725e44808735171e279a6fcc977127e25e447f890113c226fc1e783d507a2275c1b18aed17162e3c49888310e4a1db44f389e50b5a1e9c6fc8c0d03fe2cec3ea8631057a382c34d4df9920225e45c589e10cce19bc4ee8e8f1bf13a764f08dcf137d3a2639e8b62887f2f2421f88709d0b1b4c36888709c2f25e44808b8b12621db464f89e48aab19bc60c404984a2012452289cb131e24641008b8f171624c4520876d147e1cd464f412794821e9c51f4049824e01244ea8555137a2bae1008aea9bbf14ac5dc4aeb869e031c5754c6d83d209aa2aac9d50aaa0d4452c8341161515564ea8e6714b238bc517852b0b5e24ac4d0896b1cc101260938251009215544ba88fd18da274a663c1091d3531b62dd8b8f0c5b315c4e845558aaa0d04024855106de0d0c1a8834f13fa267c4dd8e890c5a16b452d8cc70a8a04241ef83e10b4a169c342845f00223a7a316c9fd137605143168a2d1bbe3a72446c5451d2a08a42d586851cf518b64ce8967133e24a449382d30a561644407858d0d9e1b4c3688a5118da223403681a101ee37d41bc88750c6218b470b4c6d80de3a146fa488d901e1b44366899d12ce267c4fe8c6d111a0f7c1f084e517893a7e00789209d3b151408485d31d36169c52584510e562dd274dc5d31d2f119c2d341458cce19bc0a24e95845211bc73d4e89937627f4169836f079e0f541e98cc718d9377e4cf89291d162e3c5c58a550f221e9c5284cc7925215442d68a5b0a8a377a636c9fd137631b44ce8967133e24a46638a2d0a56163440786cf0d9a1b44528888d09d21a64742c6191bc5331e4cf8929021201a419c833d0d0e1a14176820f1cf62e3c1158a5516d6292a636c99f1252199c3378a2d0a8a31f46638b8a8aab01246368e670aa9156e044808d048d15562a8836f125215541e783d113fa156c2d68a5b0b7a15144dd83611bbf042419c85a719970bb4177845f1aa11556100855105a6156c52d85bd0a8a26ec2d683090aaa203c3668a4b08ce169c0758109065227f22adc201133a259c4cf8929124e0b4c730855b061131b673389d28ab720242ad86ff0eda2e2a477c5310182159a21fc52f087e15920a2ca2d00d3151408485d30b49012603482d300920d3c1a188ef028a19bc6368cca998f212c5488291082131b64be897118da261a0a2c343069e23bc1a08ddf10a20e6c100830b0176331c048809312fa25c40a2814f18da03ac2d68c19130d377e1a1834f11de013c665c201198f1db47458e850df61b3c1ac879113f23a4c5bb4bcf8b5e300a477c84f109a0f140278a9106b3241474688f880d301241b78069040223bc333866f1d120d640278bcf130e266c2a28ccb0c22331c40b435985a60dbc6ef83591d0324447178c3b11f10d667458b8f18761e44548864d0f463a043d38a290c9a2a443c88359136d3a261698e8891df23bc0278ddf9d2a2142477c0491d2e1db474582d315ca0c240638e850df61c0440486cf0ac2381c6ef88ef0f22257a74cc5d118853a5e4278e958736021a746c5e916c93a0602b89b906b228aa034c04900d219cc7468e809d271cfc5764e9186da0d8c4d44e81810e0e6c427876d10a2013c32782d30612031c7208e7f15ca3a1437d86cf1d2223bc4798e809d231db45c78791149e257c4ca8b3a9d1f3a2c425841308220a443f982cd152201fc48885d503a13a3610080489d17193c5c64e89909e21341cd83c5009e0c1c54880c7122238bc47c4df98a8a31f2034c04905a62b947208df900c601a4100808706120e6c428884f009e1db4740c0c71d0a1bec38088090ac2377a6fcc0491bf2012473f82d315ca21444278619009e080418480c71d023a1639a872b1d0a2e3c47c891d0bd22d7a742c9b914923a0e2f48c429d03031c3b687010ac2110c7038df30d352cee3ea87d3057e36da453c52f098b1b6c40743598a8a17542d285a3020e040c0b8861709f610dc25b8d990f22093e373825f0ec9012602488fd12ea2e3c4e887a71d05012647e897505a601241ea84c504e60e745488377049e378c4e742758e4a20ba024c8fd12ea206416985ed098a0124139839d15222134101808706160d0406080c7134a0d6413a872516750d661bd837702ba0f4444e88a706b109d63b68275049e1f544e7878b13a1131626287251d020d044174e818e4a23f44ba82d3171e2bb44e889c10e4e0f441948327139a03ac1078c43159617a44e380f5134913167408341098a18c40648e8510613a1e295880e9d0b16b42e88c03138d131647e8975098a2e3c4e88c0d1d0724c44e74e8191fa25d473f84c5010e0e6c428884f0c9e1e445bc89cf181a274273fc2d3073e032418344c585a624ec47e88fb12ea25cc5c789d103f639e45e488811c72203c36886cf0de621d44e780c11bc618642b5412784a2049c2628c8c9cfb06b420a4e7b8026003c01d4c8d93aa395452c44c5898a323273cc77f0a1a1f4a70dc1c30d39131629f8649159e131470d8351133e384c5c78a551cef080439a8c0c9c37386c2624e7584021c0270dc64910a237e61cd86eb8402021a262c64910a2213429f8acf06de25d41e3cc7d078e2c0455584df0c2a1bac2c04271860e208405d85ad0af9049e12885ed04e228844ea853f098a) (q (ReplayFast.packedGroup 6 0xf7c1f08e1709ca31c42884e1792f2003c009801111d901c64f089bf122e27a441a85bd0c5e21041d283a3125e25dc49f88ff0ce619c470589d705b20ca45a280ed0426085c0384e0b93c219bc4ee862f06c631c44f385d11c1520d631789a706da385c2d6883518e21d044f34e17934e18bc42083a5074620f44bb88ff1c5e37164ee866f0a56305c2c8869b099621e4452819f038524be1e889d706c60f4c1ea83cf0c5e25dc49f88ff108220f41cd83a3074a104c0de892f0b7a1e1c43f8a710ce21a6a497c62f134e38bc4ee866f0b5e1a6a48bce6713c122ae5a289d69143047c34d4275885a1a6c34c81c309ce228445586dd1509092e12580491c2e245c1a783510686092c0248275146227d452189b31c5624ba13ac917069e0d0c125804904ea37140d089f31c5626c26e2c91706a201241258dc49cb714f4084833d06720bb41778e5b1aa122ae2b2869b0d32130c4554d0b8c5e342a6e2cdc518f1245e1258049122e385e4e58dfd83422722497ca170c4a31e248bc9690091237e29e857e9123127c46b804d125e001a13ac251142a068630f8c7881470684051815c84e31b3439586fc8497092c2f6804904ea272c50b853f04e222444c6891705a60e8463c883f099a390431d817d06f109c650b827111230d441a78a431c2a26ca138c3d113ea285c1388dff148518ee31d887911bd09c650b83a105a631e430c827084eb092c2f682d300920e8413a8891138a25cc47d8e17068231e468a883f06f20ddc30c863304f222044498eaf1bfa274a765c5e110613abe1a089c50a7e23f44ba8dcb06a62694757881d0b6a271c7278eb10d0e1a141ef8013001e3b1600888e69d5f3b140668eae9d8b0274757c6f506153a9e6e583531d8a269270bc8fb12e60b4c1d08d15010e0c1c63c837906ee09dc0eb809d0c66221443c88b1113e0574062806b04a9224616983a1112225a41a0834306a20d3c757837906ee17b416983a118f2345441f863304f23b2475388310b5a17847558e0711ee220443c8893113e385a764c927133a22044498201061602740664bc58d0e1a141ef8bc49d8f00444904eaf8cde3ab475588309d5b27f475789ba833b345416983a118f220fc30c86331c8232245728087060e0de41bb81f7017615f42d68e0710fe221421f88db116201ac036819d04aa1dc47564c8998f2186416983a10cde2b94761898519122f1a761cd151d7d3ab6288869e912317b416983a1121626044a5889112d20d0c1a789ad1c5e284c3378c791a2a20fc1bc86330f122f2443c8881113222547568e179c2e03340ae830b034207dc2ca8591084e21d275fc67305a60e8463c86331c2310fc1bc4ccb9c220332448c3a11d42287a13ac24b00920f4413a89c5138222446ff89d291230f444e088fd138a0f3c1b78ec306820d4c4d28ccb07a20f4c1ea83cf01fb27144e089a51d8a14fc49d88fd11f625cc16983a118f2345441f86190c663ac44e380fd112221fc13f8ebe9d6317247584ec58cce19bc72789c69d870f444e083cf1a4a23f41b789a506c22084665c5b5138e19b60848b0f19960ce213ac24b009225a413a866d07a20d3c6ff8e1513513b0605d830a9d7f0c2c75f80cc8cdb25a41a783d1135a38bc509866d1d5b16b47564ebf813614dc2c8466d8cde0f444c0890b1d4e0f4c1ea83a118f2345441f86330f1221fc07ec897114629c40e1869f0cda13a429b80fd0b2909d6024824b12d20d3c1a882749d7b16b429f8eb69d770b2c4034eb98f5e292a13ac99d124e0f4c16983a118f2345441f8633040203143c4887917922254443830b019a000c04e82749d6f080418580bb0af93ace1a883d113fa0f4c1ea83cf05a60e8463c8d15107e1864319834f06a226ec50f85df1d653ad60fe830a9d670d4450f853f069e26ec4ce89671252249c1a08eb1145a08043c4830b10fe21e44518a71112a070c06685370cd93ac60848339161e0cf417682ef0af210bc01d4eaf8cce19bc7278a2c9d5b2d944f74eab8b8e17844d74ea98e92095200fc021003e04940964ea79296385449b4ea58212052a751c0871c8207dc53f4e178a6e028c2c8443f85a639041838879013a227c0ae429b838619b2125c2d300920e8421f8251122e26344e58ea3049601ac752896884973a8c4e5898f131a245c2f682d307423a9c14d8e1706860d3c4fa89b31c5e2894295880f0d9631e441f837906ee18dc31c876d0e9209241258879147e2a0c44f876502ba1da404c84ff12660bb45f380109c2f263448b8e169d4f3a8c4e5898d122e17b416983a11c2e3a961a789b31c5e2894295880f18f220fc1bb86370c721d240ee8279110a22c412a4e1785a60e8473f8e4118f20de431b8e1711322f22751c9cb0742290c750c3510dd53a4e064830a9c2f0b4c73f83070182057221fc04907a210fc12889cb1bf20d3c4fa8e8d1365382e3a088349bf325a44e54d498cee163221fc43f04a2272a21fc3d10aa209444fa8a4306a2208440f8d490b7e1cc42a289b3198e28f213ac25506f509463178c7880e301c421f8a7080930dbc1288049120225e44f5827513b60f1e324884d10a214fc1e3427593d626fc74e89e91bf2382c1a0827512f224045c58b8f12621db44f389e50f4e385c11d87d49c17382c7494e9f8dbe1c8a749c97912022e2c5c789311c2e) (ReplayFast.packedGroup 6 0x267449389d305a601241a780c31c82217c52a821114961cbc3d4811f0a7a09042d68af30c32080418480bd025604a412282470d3a38f428685391c7d0906169834f0186390452a87a9023e14f4397811d133a249c2e28af30c3236e434c821919b238f208fca550e5e04744ce8967124e28b46aa85330b22203c07780f30db21b5c08f8a85057e2f2428687da842329544e9834f133e04740208a3905a61c0c39a821115c20904263c0eb199227f2120c92915c2119c65485c5036e043c34684f70a0a370c6ae89211b2e2ffa108ca55069e3904061811d12ce249c1698a2d1aaa14cc2c8880f0b1a03bc0798429023e01bc15f8de903ee0844120411f94aa0d3c08e899d12ce249c6dc8db70c3a1a7c5e4811f098e2a12452c8a5161f39544ea48a58c7a34b4452804906de395447e8c8d186e27343968a6b1cba20741a085ad0b6a271c29e8e4d0212396c58783e10a021a3261bc733186d323642f89d0986f397440e85b51cbe271a452ce55134918f6646853f05a601243248edd13a618f44dd88a513fa0d0c59a48a580923b744e9885f14aa18f44dd86490a7e0dbc4528a4b0e5e177c579c579087a2bca59ac5df0afa02ec66148a59d9a267c29f8649159e177c59a857d0af23b4c30788a501a61124371807d15e12cd656785df0afa3b4c0698d8e8ee70b4c1cf86db186e0c1a31ec0491dba274c169834f10be1dcc31e89fd07a238dc1948a4b12c303ac570463d94aa274c1a7853f0c922b3c2f682d312c2292c39787a90c79258652a89d3069e047429f8649159e17b4169836f1dbe2cd431ec63d0b5a3b8231eca55069e3904061811d133a259c4cf89270aa20b4c31e8960966b29544cf853f0c922b3c3d38ee5114a29423b9c0491dba15442f689d3069e217c72080c3023a14fc3248acf05a628b46aa863d166a292c3b989fd07a22a5a59aca551c8226744b3899f124e0b4c39787a912c33b8c59d876d10a60e6c5808379097210fa3b9cd5514aa17b44e98e41133a259c4cf89270a7e19245678edf1dc625844528a510f4e1dca4b0ca551dbe26744b3892713a619242f6836f1dca25843b98a508c7b295408e899d124e01ac0df8db90d3e143431e47739c820b4c59d876d0ee6214c1cd8e1092c3267c29f8649159e1b7c4b088170f860bbc176868f124206cc59a4ee594aa267c29f8649159e1e8c3d3896114a13b8e4ce89270aa20f4c6dc863d0992133473a4ee19da61b2c7284edf8e6a274a76ec2d306de34b472a89a51dba271c76689c11b9639741e8832901d6217c5708a5e9d9b192429f85c90afa034c06d8579159e393c34281090b4e10bc766803c9dbb16d440e8d5790be1ccc4e848a58c9214fc3078d5709561d4c4524edb85da3b6637388169daf054c2fa4ed584522482769c8170af20bbc17684491241355e36f853f0c92205c30782ef05da12cc5cc49618dbe14fc324881705de0bb45cc84b30ed6253430a826b1b8a08ac6ab89609da306cc30a4e1b9b6e386a72dc5c91cb53b3e10086cd18393b366c882ed0c2a205c3738af09c1708ac3914dff89221d8a6f9c225066d37160c480a901c135460c485809a2319ac51c866f145a199c75689bb068620ee2e4883a914b2c04429488d8b8a20ee29f8649159e15e42be8bab0c1e02ec0c480a902e210c42688307010201cc1cd84b70f22214a36dc2d30db51ece4fd8e4f14551d1e33589c9142a39a451c46db873e3442350c25506f9131e0fb830881870b4c1cf80c28983023c04586a0892f15140848339067a32b4177822b1aa222342368b04849716b42dd8a5b137601c62a28e4c8093012412589bf13c201c44ed849713be187c26389e100e2276c4df836f13d21cdc40e881f1aa617041a08dcb134e0d5e1ab8e4f02122b441ef83e10a02385a24bc24b009201c44ed8977127e23fc4f089bf0bda130426386330c6a22944eb82d907a2251443f8bc91132221c3a3834906522d1407880ed0146084c10b837906fa2a14538883b04aa1b6c3d984970e9525161d1883f125f09e41bb48a59bfe276a41ac3d507a629c2263c8410736131c3a3883513ba16dc34d81bd114a37fc4eb82d9116f0d2454b48a5879e0f44209836313ad20d62e3883106820d8c4eb83d1168a086c4f18b5f18e2279a3a3ce15134d19b63c48944898f199c33789dd0b8e2af441880eb06820d8c64b89d68983092c024807113b627844df89e90982269c1aa8d24898327a44df836f0e6e207440f8d530682372c1ab8e4f07be0f843428e1686af24043368d5280e325dc47f89e106de18bc03889df0cd614b44a488410bea17cc14084c1074a055c1b9804d10f2203c46b88a5085a1d1c24f84e70d321a742de81c280e3278431789bf00e2131c4f483570b7a0d244eb8841107a382c1cd83a3074a3b321abc4c713d201c44f0862f12ee23fc4d3835713ae210441e83a3074a38bc4ee866f0b5e14ac60b85910d36132c07d8df286af18bc4bb88ff064a210441e83a3074a0d5c3c3887f116d131e03889e10c5e25dc47f89bf1b9616ec1aa89a7103a210441e873107460e944f18dc50a8a331a038c9e1137e245c4f4892f0c5e25dc49f88ff108220f41cd83a3074a20d42de80710d361a642638bc91d9a275c16c8329168a047c1098e390acd3b3647f89770c5e1a64263887f11b61a6c0de83630826))) (q (ReplayFast.packedGroup 6 0x4bc6e48a370a7a171c0a28589136220cc7278d7113e602ec1a18306828b19ac4c48953122619c41a78d150c3a3afa097c865025e067c0a283d38742336a0a2c66f0cd6199c4918999028a0d0c761419f8cde3aac29f866707a23a441e9819f18f1107616087850fa90f4e49b89431c9e253a0cfc3d1079e19bc31a866707a619c40cf883487a725bc4bd8e4f130905163d989b8825f19ac1a78c8918f20d3c08e866f0ce2199c30c86330d2a1a5c09783d3083a05144a7441d883a20d21e9c1451309067608f819d1ac60f4a30ec36f18f234544a486330c3e1e1448989891c5916261b681a113610f4e024804b023e067443281a1146d0676025804910ca047c1d0853f033a31e441f86190efa0f4a21fc08f1b6d0f4e16989b90bc23ada0cfcbe50c3218cc2be83d30176067c43f43d39206243c75888f6833b14fc2f6804b0092219408f83a105a60d3c68a8ac915ca0c1c7208c79033a20fc0fb80bb017a186431983d507a615f45e385ad1c0e10fc5e4837b110e3aa412a880f0ee2258c51585351d45047e0258049023e216c4ea44c788a232ca08fc04b0092047c42d84c7144113c62ea8832898f219452b8aeb137a0b4c2f48497149a38dc4ff8cb30d9a114440785290a5629b4517449786da085a24ac20f16d5116e2d784298a5616321cec73f16c509d673d82ef02160ce2126c365042f17a465842118ba229da08fc04b0422012408f89bd06da17844328a5705a62554526872f04021b3440787a904ea0e7208fc34f05a6047c1e883291c6e03ac07a824c823f177408f8b3712aa085c5268529196d10761a780c31c8221fa1cec52918390a6e27a852684eb24ac4b5855112aa29343668cb31cf22dac40786fd083a08dc10a84450fb622fc28588c7150a14dc22c424d945e2b845264217869e25547678a4c8423012c42d804883a7364430a419f85a60e7475a4145978e37145d5412b9da2183a08fc36301fb216c4ff404b809603f408f8a1f04a2290a08fc0fd0096290c08f80fd13a6012c0958a43069e15441d082d318f234543198145128a3b241bc414581fa012c4e9812b18f2186452183a10aa20b4c75e8eb2825725a44e9411f834228e207ec04b074203f475089ca81fb012c08f835101fa09444e240fd823e0d440258dfd0aa20d4447d8973068e0d4c6e5834107420b4c63c8d15107e186431980fd128a0de444088931d5d03f663c86190a7e15444d288fd079e0f541e98eb11b7603f208fc04b07422b2440f86f5107d012e7398049023e085c4e98a59033e0d041a1834f13fa26ec42f804b028a1d1a025ca551376287c4ce8967124e274c169812b14961cbc3d4821114b6116c51c852d0c36203c56c85f30bea074c36c86d702b2012c16080070fb6235c285849e842326ec4b3892705a6084451c852d0c36203c12085f30bea23bc0ab82748423295452587a908b628b40fec52b196d04ae50f8967124e0b4c0958a390a5a186c729880e82571c0c4dd836f0bda07f452d8a2d143e04ac31880c9180507f64cf892905362f1424b412b943e26744b3892713a60b4c516852b0b1a306440784290256226c0518211073a07f41bd830b049a21ca108ce6b0251067e08f8049042e287c4b3892705a639fc0cf8747147214b430d8c670422203a0cfc049023e085c0cf8a58853704241b08545133e24a414d84970b562f9c19d83df1d290a6e08482ef05da16ac2368920833f274c50f885f14aa0b4c0cf8a4b1c6e1ea44fe82451376116c5168a5b0535116e1b08a5513a6292c39781090d9a15144cf87070e12114410785ab06760cf4343868505de0bb41ef8494853726744b389270535067e4e98a1f05a609144dd845b033e296a22dca1f08b6274a24ac0131241116e4dd899d12ce249c169819f145a0a6e2958e60833f15140cf4245818e330a10bc21713aa39a451042179caa27146ab8c5e82eb153472c411f85a60dbc08f86670cd619bc0ba89d314b228e45168d11069e22320bacb0f1a5a047c337866b0cce0b4c1b78e551d4e26944e4883b138d047e024863d114a274c52c8a39023e05d45258e3713fa2964169885f1376295439787a9196e20242998707145a114461c41d3901e09042fa8e3d0db21b5c0ac81571c461a720bac04910be047c4dd89d305a6012452a8175145a14f40cf853d13a60d0c66389fc833f3a6c66384c682eb26ec51c8967124e0b4c299880f0d96067c2d6824103a60d0c4fe8175048a1864108c5f51c9217ca0e9ca390a6609044dd819f0b5a0b4c407899d12ce249c72082110a8615040ba892113fa074c10b42418c423b5a0bac5430a8224840e98a390a661c0c493836f06c205d4120861901d617d42f9859702b210b46f542178a660f441938329042e162407c80fb1b6e0a6c30e85f31c3610b4421429b90fe2f245388a850f56125427841758a8615044908815133e24a41b08be70452308419b885307f605d43c882478d9e2942108c2d3101e26ec4b38927166a1864729419f85a614cc40786cb0e0626ec4ce899f1252249c2c8858d01d610a40cf8341068627f41208211048b177c76942118c323b5c1084241902a150c2a08ed50675084630c8c4904e604a20e1cc0d14a1067e299858d0b2239043b981290c3a21fc095c8a31192116c036829a82531a6c34c819f038614346f8411f9472) (q (ReplayFast.packedGroup 6 0xc1a66cc36715cd2bce0d7811295d71b8437188f4958336d45604a898daa2a22543c8131b3d1bd622680fe828b1bd413a814515d62bcc5434c3f8022004c01c4af387420b4c3108af28dd717942eb89ac828b00fc13a836f0dea20e4375886907420f441e78ea113fa051461f8cd89aaf073c0a74d1183320f3266ccea1137533263dc871c8dd700fc13a88690dea0e841e7814519921baa0a2c1450de933261a083510826073c4dd4cb1805200b42c14b7f8a3a2dfa37ac03f04ea2f1437a4ca58bb22d92644c43d0af12f162f1886316a12cd656c8a188deb00fc13a8bc50dea2cd452c85d714421c342f289bc966b0e6c1698aeb19122cd2646c73d0ff92cd659a8a1e9913267c4948b1c8deb16b437a898b14b11bd61e883cf05a62bac2eb86f5143d2f161e883cf007e0b4c13a8bc51caa24a44cf8a5910ba1bd41cd8b010cae148c36481cf0c4226ea37ac9fd10ba1bd44dd80c7069e330a61fc1cf06c2105c14783cd033214943644c378a461b2260ec85d10992f8629685f4978b00fc72a8929133e296458e8a1e8c3b0b2c401403f807e25e430e4b9d8bc62d9a386c5bf0e1925e601f8275173a25e25e0c72f0f521f6a5dbc8671c292e9e0a289b8973b178c1e9896906862d9c4fd4b3f88260aa459bc28f05992cd63108a8695e7175c50f4aeb8b5a262a543c5e5137529de0e788aa92f300fc1e9887b14a922ae1b08bc090f70d444b4403f84ea00fc43d88ab13a925260e786c2915722ac4e848e190b2194c2c186c908f620b2455c85911fa25d4169883b139e22ac2ec85cd138a271c2958e009157216447e89751076273c1698b6513820f4447089c7163620c43928341065203ac58a89c91156271448ac52d1c0122ae329853d115615e2470c85916ca27044708b3f0651238642c8b65138203d46f789a4918314ac4e248a98a7e18fc2be48a188a22bea43dc03f04ea21ec45085e310ce2382451c52d15b1228643385e318861a8c5b282010e6a228441d8b770df61dbc5238e3713f1228648e8e37120921ee43385e31886292471b8b6513f500fe01f89d510f6274a449c5b1103921ee4e882d304ea21ec4e38893138a1ccc45089cf0d9e203c5e985531039228643088fd12ea20ee6f186591075226e34186811cf5224e43088fd12ea194c07f8dfb087a2f4c4e7487b85a60dbc43d8ca5138921ee43088fd12ea0f1c6fd89c91142273a3edc08f011a1f6a37ac1cf06c2104a351c6a30de9210e014802d121a194c2c146a38126025c35186c886af14f42be41c3839e173c61f403f90860b4c13a836f007e199c44983571252267c52c887b145a172c5ce8735040220ec0e1487b933e24a433386751472190c1e38a1f0402226c2f2887a9137080436181cf10f726ec1a78c3a9077378c68d83c518591bd604980970d8d088e5ce8009122a190c2a2883b0c2207240b840c38ca6214201fc84311261bd4169827501860d5c4dd81cf0bca088c51688c1143e20ec51c852d007d20ee321867b0d85088e13a835706de0b4c4518a1f0a5626ec2f2803f807e203a037c04d11b900fe4dd81cf133a259c4cf8929124e0b4c349873504021b4436686d303ee226c1a1839f129221fc5e4887b1152236c542803f01822e9c15e8243044601bc287883a929309cc1608781185a1f7428486c8873f0b4c1cf8e9291370b4c7208e7f06122a1c5e441f788861dfc73a40c385a609d41b7834f1136390406181f7145a23041228a1e9183194c07f8e130e6a22ae21e88a58d9e108e3b786f883ef26744b38927069e228c50f80c70b662f0c2958c19061215a440780ef03ee108c2648a7e9147267c4948e13078e28e4450c5331c01226e1a78c769127395452a4843908609d2446c0c70ad121ce2e58a769087218437aca5914ae0d5e1a88c7684eb01241ab886506ae012c4f089e70dea09d241dc7ad057e1f6a3d9c6350f0b0e94420469785da37ca13ac6970096279c1ab89e104ea26fa20ec3a3073b1e1441f427584ea0e7439a884313ae20ec16c87b306820db420e8329134e083c07580f515962772421c73504ea0e741b187b3107720d44f1405180a2306241acb6b0efa2f8456247b392aa276c3b9c62f18e10e763d187a70f5227944f186df0e7e0e7438e871b13ba083c228841d12aa116c4ed441d86820d8c455427592ee24fc47f83cf07aa0f444eb83630e6a09d420e8c710c6a1df459d427592f224043d187a70f5227944f186df0e7e1c7438d822904561184232827500751d1e60188a118310d5e025836f0e8e27a44f089bf103e317c40e83411b960d541ab89da8e8f26fc39b89e88d2f012c02489eb10b61a5a37ac6670cd619bc4ef89dd0a8a17442d1845108ce32cc4f14697809627a44f089eb0d2e276c4df804910be279c39c8c5e8db31b6410a87088d2f012c4f489bf0e6e0dbc40f881d0682372c1aa835786ae269a34ac8c110fe07fc669435786ae354a07fc53d0b8a15e204dc09b01fd18f629f86490af9012e024804b10ca18f20eec1dd1d5118f60258049023e216c52083d3148904be2688614823f04bc025804910ca047c30ec3a119b62742097c11f0096012409788650c3918861a78bb68c3b0e8463c883f0c5e16263be8a1c833f14f429f8dc8833b1d044194145869e25a2097c04b023e0e8441c82d3009221940ce86670cd6) (ReplayFast.packedGroup 6 0x3b844908821060e31e42d6800d0016002430c855f196224e2770cd2507a20b64006800b00123b84772c5cd0bce244454b88ea9dc3219c17b83d1001a002c0048ee111ce25e4006800b00120db447587411a4a0b6458d8ee3952e2442770c8370e823b7617b803e9aaf00a40138d569a4b00a40138341068a0d1c47c8eab12512b3e484800d0016002448c8d2511da06844718c79001a002c004862f159e14fc49c4d25803a00a4006800b001200ac6a6831f12420d041b38d2511d522ee20f849c875721e445d83aa9a9b0074014802b1a993b5e1a58c769dab0074014802b07860c82769c01d06820d1c6c289009a9b0da418f42f5875a0e42128c2ad0599007600e8ed512310076004800d00160bd449a8d4d003a2434006800b0012094449080271da616c447c81c312793536006800b0012094476b8920803b007440a802d0052194c2c04cc38052009c0e785e5028d2efe2d88c0285eb3b74192801d001a002c004825112420d041a3890105ea353200ec009001a002c4968edd003a2464005800d00120d041288921198600a40138ee1126a0b8c476881d06a62efa770c00b001a00241a082511242330c0148027069a20745dfc8f90b5a355a00ec01d177e20f276fc86110a13b4e006800b001209444908815005a00a42d685bf1da50076006800b0012007473f4edd801a002c004801d0036094453489209dab0034005800904a2248476a8ed79986207276ac00d001600241288921102a00b401485ad0b763b4e2bf89389d9f099c3b24bbf902a2b3e006800b001218643178acf1271007600e8341001a002c0048251124220540168029103e2efc39285ad1d9e15fc48685bb0a4a2462767c02d004e16b424746ef8dde20f2740c563061139263dc8e888ddf203c3778564977f0034005800904a223ce4108920803b002c0068009003a24e46618251124220545df8be4803b002c004800d003a23cc4764cc3801a002c004825112421cdc47e48f3801a002c0048251124200b401388f31042207c2d685bb0e4a2464292848e91e70034005800904a224840bec35111f9028e0dc81b307290076661801d001a002c00482e3120a35341cd82e512120f0c496800d0016002440a8841198218640a88acf0c22243431288e2803b0b94484800d00160024128892105c624146a6839b059e2054479801d0cce0f0c4968945108220fc660861902fa13345678bc9121a226431786251232238c051867b18362442661c2e3120a0b941e8890884a3330c4808009001600347408d4d078624b41cd82511c9224347668e6112313b362e68ec990ce2d6a740ccc306d22402661c00d00160024661892d10b63a02761c6d10da62a12740c0090016003412885d11062239c100834104a239244868585059e3a02661c00d0016002475a8cc29d4b00a40138ea499870944661834115f9330e1288e49121a17444198cc3018e0db447c4cc3859e00340058009061f330c473425184a20c3c5e289249d7f1d0475b430f861e094475ec8671d6f178c416430f9d660024006800b061e0a7c4964eb58e823aa600d873f1d513ace39f891c9d5f219c2f18b5a9d57179c6ab4ea9853e23a2595c34f11f90c3e1288859061e2caa751cc43123925462958c22861f0d040058009001a094442c8ea310a20c3c47682cf073625444734ea384a22164488800d00160024329890d0bc6310c75188e89d2736542434df584362daa128c00d00160024749892d1bea2bfc6fa891112320024005800d1d2624b412885dd121a3aa448e8619001a002c00482170e7e23ac41788491a9a2f0c4764ea9921a3a8e3668ea29cbf1d044174df592220024005800d1d2624b412888151cbe37d442b882b10523a9e016802700b20a6e245829b091d2f0e2d78bc29beb246448685af0a5619bc30c800d001600246fa88eb1d4e2be44764ea785c62ee44824ea38a562f6a6fac90d0c320b3c006800b001239046fa88ec9d27094402a8059107220543328e5f8bba2f9272cc29f0035094648c8815001a002c0048acf121a39644968e5f0016002400682e311da0bac12889089cff1df400d4e73888629fe2208a7e9cbf2054567890d0012002c0068e59125a24643178e5f10ca39a6638801a9cc318bc4204e5f92322054567890d122219bc4828ddf1cbe23e26efc5af1bbd397e1b68b0a9cb3396442d82f510a137d633785af0a560074407858d0d3213a46fa4e5b837a1a6a72cc00b0012003417188ed05d6012c4844e5389fa185217ac00b00120f0c1d982f49c9320542e38be49c830dac58543578b860d5a64fc203193d38fe1b58e3d81ba0c7271bc05d00b61e7a716c741091d388e1e483cb00c1386e46c864910a221341dd83bd09be0182708c61b15f137f60b38614911b14ac2d9888c9be714942464df1885e11c2151c39305120e62129c1a70d81076615181d904a537ae64083970562345a644c6cb1022322437c4de98e6a363234ac50f0d2a236a6edc6fb10160c12470c653109a214414b88e100c2136c1ff86c891c306440ca88e09b770d7c1ae8d549b7312f42224db7931e0044007893294fb07ec53e4d9f8dbe376a6cbc3a71b1f1e2441f4d718da60b54407483586be0cda14fc7a90e4e1b343be8ac50df22bdc5b58835107a20fc3ed87d504fa132414f818510fe22cc1614d638742))))) (q (q (q (ReplayFast.packedGroup 6 0x10641b4892115c605f60be884e92530f0c0c988508cf30f0c42f8679124b1e5c427467990be0f0c33c8850923b063c20a4679801219e41b4892106ce23ac473834111a630b449985c100ad24660c981d090df06340b9467991a6217c1e1886f0596213c004867916f121be004885f07862d5c20c417d801205f447a803b007a01ec03e886f10260b3c171893512321974327893911c614b456c88e90e461c7c3ef87ca923300244698b791223006c76b88e690df002442584e111a621bc5bc806100360a54399890d9a060c6a437c84b0cba19640cb893912660c742dd886e92031e8c3d48b9911d123e610383209077081c18d417d80121e2c00d88d302fa1e4233cc851032e35ca0bec009079601e401d803900f605f44908acd06d2216c4288193032e104c18e82e507cd05f646980270e660024499881d02fa16b46ac88151b3105f640f8c5f068236d449c40278012009a02cc443088229f2015c5250e7a1222014c0f30cf21642013c861107500760fd82d5061100362f18c428017178c0ce4009805600340058009003a16b4013890100520d7c1ae8acf124100a67778027803a16b4014834102fa24a402c88f9004e243448e8d571231016602c891102fa24a4015800d001600242d985b71272246435ec867194901660be89290682003400580091d4a1af2014c00d001600240148ee1124100a6014801d123a016448c491d8056003400580090b7a16bc47c893d06ca3a9202cc01d0b5a0164111c867106101661b1802a805300742d6800d0016002449c8cb10c3200a4496883d0012002c006801d127200a4496877d124a088c488805900560034005800910d2329449085b911f20d847794223801200340058be480b300a42d68058805316b46588653044616b4006800b00123564014892891fb1b7c3e28ece91e706bc08a43598fc61b1200ec01d06b200ac006800b00120d8c47940578e6e209202ac62b1081007676a83590056007402b800d0016002447388fd00361df414f891d1d4e24a46c28eb512aa23b4486896911ca0f64598833704560b3402a8867165e2462753c00d0016002447388fd00361cd477d48fd9daa0d64006800b001223f475388f291fb0034005800911d63b54006800b001223f44948d85033a23b42ee85e30ba2243448c89111de318bc6144eef9b0a240276ac359001a002c004892d1daa3acc4794ed5801600240068ed511da00ac77e89290e82216c47388310ba217a44bc8eef11ca3bc45984efd8e4a3bee1ac882497cb2f9449c4ef98552105a77bc86117f13bd6209840f0ff221aa779c5db1aad3b962998ee49de300ac02b800b0012045419a807f035208bc20b873b05993bbe015801d001204e619b833b07c2045202ac055001220dc20b81a902713ba628e87fc9dcb19d42c84be58a7a17145f24b2b8a6619a42c846bd965623aa014c02b1dca2d92013c02b0052009c71585e1029e32c435e8ee590b60162752c02b0baa3a92769c62f18250d660058009001a0d0447e89291b0a23b4015832511ce0d3c47c8ea7125a216c1ac4eb390b620ba6c2c01d1b0923f605f88fc9d47183c28287629b9b0d840848b30962b04242e78b149a9b0ad41174139827204542e681d0959f23ac2df85b9159d0b7616e8531101d34961dc8320959f24f41118938920b189442048df8a5a18942b3455f90c62d7a187c5c911bd01261338398805b0acc1cc402b920a003400580090056012476989291a8a23b41688eb3125a0ecc42d88510c3200b45678bf91a9a238c475852d185224f42e68ea2805b0124004800b001a3acc4968ed31252216c0158d4511da241401680291232349477488eb061e15fc29e89110b6e157a187c34505a200340058009121a031c1874d259232002c004800d1a4a16b4772855f8cde0034005800901ea3bb449c855f1b9a238a759c00b0012003476989291d6624e441c8eef0bba016602a802d005201642bf8cb10a7e1982777c5d910ce20b475ac00d0016002475a4eed8cde377a759ced312523bb475388f89a9b179c6a64ea786da003400580090bd235340ce801b1d4e0a7c7594eed920a002c004800d0056012476989291a8a23b45c988e69dc708b438e4909845a1c8a421c7871cea132441e439d874e0e72078c3d701e20ca22afc02d0052192408fc53f0b01012648289090abe012477188f9001a002c0048921125a3b544768347023e399c4218918998716c44104843801600240068ed511da0d1c1e882d9065203ac661411f801600240068ed511da210c08f891890870024006800b1272176c4214ee3801a002c0048921125a0f4416c834d1dde24e477689191086170c7714eef8012002c006892d1daa0034005800912421c344764eed801a002c0048ed51a5a23b2111c53d17c901260058009001a157c4968ed510b62414111804912113bae1e882d9152d3ba6014802700120db4717814f1dcf052c0e2811a9dcb17a447c4d258ba224f2111c00b0012003476a88ed12120f4416c8d2504463b94751c80f10b61b347514d4d86da355a111cacf10b6003400580090a5614b449e88e30b9a19ec1114acf801a002c00489390bb2210a2afc909120a2b3c2af89011da635344944ed3920a3b4c77346378c6e20f2773c00d00160024770c81f0e6e239a2afc2d9001a002c00483a11a4a) (q (ReplayFast.packedGroup 6 0x19bc4be897108a216dc6d9403f8242263c3518993007e268c6208b2e807f1a8c4c9807500e601dc42d8ca11c2e25d401f873b12fe20ba01fc85b12ea01dc03a80731942385c04a8093007e25fe100834106c60db44be897105a230ea351c07500e601dc64189a31942385c351834106c60db478d46a38d4601dc03a80731906268c6508e1710b60254049803f88320ecc01f897e8d47320c4d1885b0d46397c1b1897d12ea30c43958cce990704844c7807500e601dc14f862f13362194641834106d20d8c1b68e171e3725f44ba89711cdb0b4412246a3812e02543d187a9133621943514ccf8d9a1c2263ac20d03e5314e1718834989715146434c418efa266c39d8cae8aab16bc2aa4c0b8eee1b3c06286fb073607d418d4c078c3e2a325dec1e1040d1ade3c08bc88d471d0440241c38d9a1cac5ae41218d460484433899e8243024c35b80970242260c2eb86c1012201cc03b8f3d0d22301c620897d03862ef2603c1211306175c35b8093012e1b0403b80731e7a1a4460384671815301e09089830bae025c0488c9109192fee3e6876497ab00540b846a38242260c2eb86a28d6f04844c1863f17f504865ea8121012e024c03a807300ee14ac29689870d6e37dc2e7867b0d812f5609085e5180e04845ea89a30126024403a807300ee1a8c4338869133e266c78d86b71e7a37dc3128567017631d40a74c0797aa268c0908097012601d403980770b5a1a8c4338869133e266c78d8ccf130e1b0479e8df7189618942968d03180d30ce31c8840980f025c0498091029e053405d85a11cda121a5d2c36b042d04866298097012630cc5d286c50cce1a8c29589710b6616442c684510bc614ac4b885b3012e02444cf8821103a04843928c06974b2f544d18c53186625c42d9809501261864027899f10422e944204f2183d20e6266ac54b102d32fe063830c9537153454d4c3399aa314c4b885b318661c9440e899f0e7e3cb44c94c3398a614ac4b885b3012e0244619899f009e178c7908cbe98a7261c7a3899f1e4e218c4cd8f2d18a53d363be8f2e9e9716fc4104f4792e216fc4108bbd977a25c25eac86117a9326e259860e97ab1a8c7a3899f19363d1c4cf8bd50d453d2621988169e8f178c3514c5798ae266a79ec09701261b0433d8f3c9e8b0c7c0538be49e8706fc34d4f4190be2b8a79fc43908e13cf678d89869e7705bc1cb4ccf97f61adc2da85b1199d3ce63c3883c81d3050c0744f378eee1bea79acbf1133d01be03785109e67236c2884f318efa1be2797c62510793cb642c829f13453cae21a844e9e5305bc30a4f278b9a1a8a792ccfd045902c605980b1102d3c6e5f88f1a9e47053c0a680a702353c8604b80930cce19bc360898e9e3f03742be4f1d8dfa202c1844f1b8126024403a807300ee207c40e83410b6216e44c18971029e037470b835112e937c62468df1091d3c661ad831c9e2f0ee478ac2e507213c4e3b7874a967b203459e4f1193da33445054f0f8676353419c4f0d802e038a785c2690ed13c261da83b700c13c1e17882f312693c161b580409e070ec40b3819a9e0301042444eff86d23a4461489d69dfb05445f04efb8a7a171c2bc4ef38f8a0a7c4fb4eef89c206640304e1d8a723872770c2e51c793b562338ae11d121c846bb81030dc600ea767c5250e7a25f423385cb1a5e3b547678ee1089e2ebc26f8eef1de63a5434186c1035216a2779c7bf0d02141a777c7c10e420aa44004ee192fa1cf423385cb0a4a34bc7678ed50a7a2b8465481b70d023a545cf8935014e15f276ac97d0e7a119c2e585251a5e3b3c26e8b970caa2b846548061036e1a9c3408e95058e2e52767c0190a8e10d46bb85a30e3e1f0444d4eb59d62196460e8b790776213a758c851109a0ef45bc4ea78f220f2c4284ea58a4a175c35f4e9592fa004400780131269244617382e9122139ee29288690d91394e01280230e01388e16e82db10e9386e29f8e53175537ee0598d7c9bc725c40088013001e23aa6e0c2d1196d04e640a81389b4b065407040098012386a560c0091581368e0048e229137002444d4c3f801230fa68dc0091a3536660048dfa91c300244704c7d801231f26c2c0091d6124c60048930971700245c54d8380123a526abc0091cf50f1e00483c69a7300246f14d1d801236923cdc0090f3501ee004807a9a0300246c14cb18012368a03cc00900f100e6004803880fb002403e403b801200ea652c0091b3100f6004803c973300245cc4c4980123702616c009189130760048c2c97d7002468e4be580122faa5cdc00917352de60048b78963b002458e4b0180122c025c7c009171d2a460048a9080c30024030479180121e42547c009151d2d5e0cc818d072924a6407883d1a2a1084319862f1a01244600488150b8e3662469c18b02e119e63298c1c8283002401d80391252234c0a0885b0cf224d4488892094fb0a1c135490180122402494c14110c224cc42d89210cf2006c1a0836711ce23ac39c8d38828300240a08679078601ec4278291059905f614682cc82830f0c4288009007600e40be814111a70b8c19d414180120f0c0be841911a624a468d867900f224d442784e10f3a0a5418d832311ce205453e81cf028203745ad8d991242296c567c34b104129f60e8865301c505f61e1836902fa2482494c3c31252) (ReplayFast.packedGroup 6 0x27727ebc8150a7a150c09c8fb9145e38f466dc39b19b53f1e29e83411dc2280c2a18541127a20540f089c71dba0d547e389dc9fab0cdc19c89c706a20d544ee89af01ba2eb27e9c53d0696271a7e8cf5f090d3f3e29e8739138d099613280109f9b355440e4fb98a7a2c745158733103e14f47dc853d102a271c1e18fcd06820d5471e89ae9f9b14f458e8fcb94d228aa7e4c815040a0f241904fc7863e03744d747f78fee1b0a7e2c397036205ca7e1c3b1075e01827e0c8531f7f0ef47dec3bb00c13ad642e8eb49dc33b8429e8fbb9cae271a7dac53d0e6e271a770c53d1f6a27c41a38ee113b93ed629e8fb51f7327741a889c69f6b0d0429e85430a8224f440a8fb51f6f0f6419b4fb5868207845734ee186820d344d783ad1dc13ece12e83909eef0e347bb4fb186820c7c6e54faf8f761ef40074fad9f5a1b9437388e69f5b1d8c3b482b30f763b127d5c81110e53ea6394873713993bbe39b89d4807f00fc7774f05807e3c12780c03f1e013ad601f8eb49d6300fc7584027807e009a004c03f00112b0601f8ac09b4700fc6d1489b807e226a68dc03f1a35366601f8d9891c300fc4704c7d807e31f246cc03f11b12e2e01f8b8a9b0700fc6c143c7807e0f1a69cc03f1a71347601f8d1c8f3700fc3cd4cb1807e32c2008c03f0021003e01f800e802700fc0094c2d807e30b260ec03f18392fae01f8bea973700fc5cd4b79807e2de258ec03f16392c0601f8b00971f00fc5c74a91807e2a42557c03f155d018601f80608f2300fc3c84a8f807e2a3a7d3c281075521be1cb8391036221ba7d2c73d0f7e11943904fa3807e30940078013002200f43904fa1807e192c32380609f3f0d747ca4f378d9e3cda7cec03f1b46213c7cdc29506413b1e01f80131d8d3e662a481129f2f218c6044f09807e3c227cac03f158238f27c9c297052a0c8a7c8c0d906ce35ca7c7c6e10dc6239a020c03f0e7e122424285e900813e3601f87910ec93e2e01f83bd07760e040308a910956184a1acc7e106b13b1601f80131d89361601f833b0e3e361438e4f89814e044a690c1b91a413e1e409871f1aee3e1615b822c9f0700fc328865500c13e0632386149eff1da43b182b304d53df608b81ba9ef700fc008800f002623927bcc7630ece1b9c7bbc2b104d53a9e01f8ea7109924c601f885b12613dd627d843709693dce00c84af04d93dc617982f111d93dbe00b81149e1706bc7854f6d82ce0e5a7b5c72913c53da623185a29ecf073c3634f65910e2f227b1c2cb08313d8601f87ff0ffa0b2c2918c1d16022152086c10d00f130160da80b880df18bc33785af0a56304c601858d107a210460284430302115c3c4806e9ebf00fc020432d87a20b641964f5d84ea27627adc29f13cd3d6601f86b3039a2fac4014f57814a056a448c17911213d56124874c9ea717342d14f5184561c727a7c62f15193d1e2d78bca9e8b1ebc0e14f3d807e1d0429285e3033a1afc1b680411c5a12342178b969e6b276416c89d69e5b134c25b4cbb941a270c65d8a089e4f08044e14f1b80b61992789c77d14193c2e0578170987f00fc0078c3e9c471b34383872b0e4e2742685cd0b142e18945184de984c60e426f2cdb90c2e183c0c684d90cc936e627984cf0a4d369e5d786170c1e063426e86649b4300fc0088013001e24b26c7c48b091a135c2274d85836a2aba6b2c2b71849355e08885a4984b00fc6124d31807600e419f4cbb8efa2b520a2c2f70289327e3b78de880970bdc025424b8aa2092a5d8c74517611dee3bd8c9e995f0bbc6b247c9807e062403047c78f8e020c3e44695811e1a52094ce07025132864058e22991716dc5dc405980460162028c5b300a1092e2de824a92db10d44b6477992361de2641c6cf1e2507de39a81f698db14f46c2442d885a379262bc5051b4131264088c488cdb1cac3364c518dc6369a620c6e71e15107e20f8db883bb09e40ee4af3855e31b253ec1e314f92bae0578af289eb1b7c575448f891613d42474c3d807e0044007801311d12e065c08c3091e702bc4794c31807e003c009801117312d8601f8b60984b00446ab4c0d944215545174bf187662142556c2f1102d29ee42d884c934719ac30f8698933f0b8c084835d0675266e00a80e0932f0b8c5f28f45002a3c3a4c9c0eb0aa9263e2a78816930f0e844224983874220fa0f5c1eb045925fe0f1820692fb0ee4429445390ea114c383497584d21d924b8c5c117b1048600a81e117c9024e00c844e81230b4419540778da6075437d40758e663032039c8c5088900fe03b807500e6024470b803f133e04844c78093103a317c40f85ad0b6a260c61e8986812b0e8c6c74093807e3cd2048c03f133e2fc401f899f012a260c40e8121131e024c04885ad0b8229ea04ac095134600fc4cf8121131e16ec3178c71133620745ec883d0e4a32bc4c94095807e267c090898f012a260c2dd8974812b0f0c04a809300ea01cc4b883671c7a3b8420782e307cd25c6090898f007e267c4b885c112eb265c7a08c568d470b446984097802e0382027cb651c5e044a01fc03f1306013c2ee809713261a8c4cd829f0f52268c42d8b6512fa25d44c88bc71df620c4645847315a125d64c985dd184a32ea351c86518122ab204bc03f13061774090898f012e024462889550e7e261c1b1836d091a))) (q (ReplayFast.packedGroup 6 0x2842852c81d04ea283a59cc2d31671428e2a285a2a143052c0a6818f01cd427e36a8708a13b28742958a2aa1372c0442950999fba425e1ad831aa12b280c2958a00a12711f4848c4730b45423e07080830102006400a843d0e4a113c5d7805d00be11f40b883e7211e1d0439f86130a0a3de45b28b7710b641ba847c0e101022ebc00a8019089e01740b8843d0e4a184c30a86850cfa14a4833885307de2132846ca5b211720748214c1196ee0dfe37e8bb113ca08044e740e186fe386c1c080e102ce0e346085089903a421e5288bb314b1304629f844d182142161fa83f1100541c61b38e3c9823018417882cb18220a62821ca511762296275cceb914a10dfe070874101c20bc400c843d0e4a113c5d7805d00be310439e908510221514821867d0c120dfc10681e3075a0e5a1bfc2f1002a0dfc4298fc121050dfe52d82f106fe07cc107881d14a22f345255043803203845d78725087a113c02e84d70e7a42144088c4116ee11f43099043071a1e8c3f386bf20e207d437e507196ee0bc40f9820f0e1241c2842cc410c2a183c1c086850cfa0bc400a8853210630447e0508394b6420440e8bb114a141c651e8a4b18be28627e0c32119b2038a070c2f11f8241c429f8e1b0702059c1c6801521061a1423e847f089a15f40708060a1070bc47e090710a7e386c1c08167071a005430784a309f601847dc847d08fe15f4070cc1101c1420652689d5188a27aa83fca4920fb293c4e88cd113f541ee517866f148941d651e866f144d0fde515866f14810386040829907e20fdc1ec8d451e460382838cfc105e2006421e8725089e2ebc02f8c410e7e41c44088b7720ea108c4be8853041a0dfc0f9820f20ee2dac4e69079993e291a83bca49179a293a83acb7720d941c66208615070241c2839ca57149a27546fa89fea0e32ab4365885320df41b4211ca570846294a836cd8b0df141ae5299069979a2932833ca5b20ce207452c506794b62074822ca1f208a290a82fcc410f8e141a7e0cfc10a7e417a587cb0f13d54196516866f1485418e4e88a551caa279a827c6e3102d3f0621e8baf188211cc82f88110a5215147e086090cfa1414827905d8766214a827d05314b64144827905d0aca18bc82cc29f1479413e178872303d208a41cb83ad0aca18bc4e58a4113c227d41a1904e9f8310f45d78019089e017c23e905f0a8a204462084d705e21c947e0861320860e341c087c70e2a07cc0fa820d20b2418635f83fb0d81416682c8a5714b201d4529505fa0aa1d0a82ec9991492248c515905b80de290282cca5b20ae41446c5905910121bea82cc5690aca02ec317831d0682413a82bc81d14a941563718aaca0a7295c52c8bd314a5414650d8a1d17a6287a827ca69148541365168a2b17a628a2824d049209626b42db8a16a09716bc2d989b2a093289450985bd135d411e5128a13208b18bc2b24fc1a08a128c7e050458c260e0442950438c1e14fc22784d708e6141a480c9010f521e9c27a88e8a0830d041a3833b1d2940fe1728dc49edb0b943b2878d17d63c247b6503d835e02bc08d503b8c962f1a81cca4d0c4a28ca81bc05d00be0f327b3c8691ecd1ca63948cce9937152c64d4c3790d230da81ac4d709ba1b22819c3df082d40c654883c50c9e190c46a83d902da104420a836103a124961e489249a4b0b94692502f8a7e386c5788614a05b1eec3de8c3ea057111c24484cf087540a60308fdd1fc1409e2698c40a04b13747ee4b858a4a2e12811c1392043172478f501f81ba0c3a710c1531c41407615a822c9dab1cf476a501b83660bac1cc8d21051209b280cc10906c20cf27b4c5c51ed1405e2bf8d6901c14056236803ca027359438f50118dc61c8c3df87c10021403e08883e1067d40362368722a0170f641c9500995c2043c7f850079952171427b8d5ca00b0aac40150038a0a06e415c8010a0030f845b082e306b60f7c61f833a9fff3fc43914ffd8f8a1f0c61f4ffb8f7e1f0461f4ff988da11bc007803c9fef004c007801112792fbe30c8bee9feb065c0714ff39ebe12327f8c6e30dc200e27f7cbe501c6016c1034fed8e3a08ac5c04feb8bb63e0c2be4fe985520b327f3c4e110b63f9c20a841103260db4030828b072a0e4467081a705e6190c0b94fe789c20a44030818d16ae0e4c15382f1059a1e2c1364fe58ece1d8c0f8826a9fc70d845984fe181b20c727efc5e505c6267c0848e4317ce2db45b047f98ff21fbc14c4fdd87820efc0304fd79fae18427edc53f17563f5e30781670956018264ec80f0dae32727eac8110ed625345794fd38a9615344744fcf90ca30227e3c3651ebd3ee62e38ca29f6b0eec4444ee1851209ba69ec73f1d652b0642d8d988a2f214442687951b4504e629e81391f75068640783710e9904e609c8fb5103904e62d6853d1fa627c47e783df0a86150449e83e100223f1c5158fb9145e3b84501853f144604e44ee8353034231e44d78a250c3221a428e8d3c827314f47e989f11f9e0f7c2a18541127a0f8400883411f8e28ac7dc8a2f0a7e288c40a8fd5027238f41cd8c2107da2b044208af50a2e18643648a249fab14f41a085430a8224f440a81e1063e271c06e8355135d3f3e29e8fd313e20d042a18541127a20547ea4fc79f9e207c3e8853d1dc2280c1a08fd313e23f1c7eb8fd99dba) (q (ReplayFast.packedGroup 6 0x32927ffc3db1a9d322686990cb1a9e3ffc070843d19362a6c7ed8bab00f601f401c803d04c20e04429847d08f636842d490610eca1b2c36f8c3d053e006c3a08ec719123a9489e5061807a00e42d4807b00fa1c948a08ec720c2447a644c72519121bf43be81f50ff2006a869cd4f1ffe03845d790b51e52434c87e91090a0a004c392893900fa450476391330cf6317c6db51418e821cfc3e651098ec61d9c408838d0c2943f615c8a6f00f5434e307861310220e343b450cf836201e42a686109a9f433c0708fff1a9e432c29f90e321a6003c87e8e1aa1a7433c0708fff1a9e432c1f3853f0e4a11f423f847b0892442403e80391a023fdc86986bd1d8e20742dc913f970e23aa89ec013001e1c9488f50e38a7e43f430850cf81c23ffc6a790cb0a7e020c15c82b1055642fc89d8a6f0dbe12ac03d847d08e611ec2be90a901ae029c06a8bab15a2018434790cf04120a6443390e2a19f0aac15c90b90e853de68678a589a9f2ebc85a913b1a9e43a43078c570a0a3cac02f8f789a9f2ebc6a780130c2a113c408805f1efd44ee15c8dc71ef144e6490893918be24ca89bca9b222e183a89ac00f09fa3ca62a68f28a267248449c8893127944c67ee8c6585d23192897ca5313fe293466889d4a25b21043178a1b19ea2872895d12b21b62772895cbd71dba2b66505909515b2282286dc9d913ae27944ed90db13c53c465048f11138544a652d867d0026003c7fb85b11271449e3e58c30a24b19f4822ca5b103a4112891c3fb0d7d448684c835b09a244548548612a16f290451e8a3f13ea42dc4e5511d9fba0c8288dca111dba27aa7eccfd91405007e00f88f6a23320744905105828e0cbc0a74fff81c210f43928fff0a7e432c882902f02de0e0442991170c1e0f6c88d843d223a446288dc6852235447e6ac881ca23b19f488dc013221d44662248d00a22f2bc4218807ca22b0b8c18f51139e4e2762888c9ff13d628bc35189bca21f36845d9cbb311e944361ad8958a20b44147ff510b90ca2d92884c6850026003c6525105a19614fc88290faa20f16946518c3f021e11a401e5105a15240ba881ca0d1ac6279a880c34121c943fe81790a9115143f685490fb88fa15f2836ca0f14d228327ffd06d20ba3ffa87cc209053143c630a816f21db32946804fff9ffe41b407090ed21e2437621e872521b943de007801a9d533aa449650f181c241b47ff874121db2ebc85a83d921d943be8778920a1db10f439290ed21c2003c7638e9521ca0d2c76250ef91ea2f4c00d50ed975e1c9454d860f0a96151487490eb927224844498ff6a16f086c5444fffa0da2ebc07082b9056a0ac415590d70c2a05bc1c0816700f6214c239843d0e4a11f42238061053207d485b90dd1ffe327a85bc73d216d327e64f9050a1cb207c843506d975e42d423d80e1087a41b487683e721d642a46a7847d21d24394307850521de43c487a8a7b21e543d61718b82a1e709d45058a0f17a62832878c3f507d22152877c85f21be0fac42a50ed975e42d421e872507ce43ac8548d4f21d2183c33e90e106c61d0439f90e7215e0b8c4ac50eb88f62ebc30a8613102a152c2a2854d0072340401d847d21a60cea874c54b0a9a01f26a7c013001e353c22750e794a61b3c21150e18d0a19f452d881d143e294452c8f4f148541b683690e117154396430885521c70fb436450e187de214a86fc85f100543664698852a0db2ebc07090d70c2a183c86c906ca1a70fd486950a9815242a27ffd0531b163ffc5bb86f89fff169c0578ffea0db0ad415c843d0e4a41b486ec73f20dd41b6239843d0e4a414c3a187230d9641b286dc2d90a562b62822ca5b143e2964516852b2089436603f847f08fa435c15582b9010611ec239880307be42e484283fb0d1e169c0578aeb2152053a86bc54b0a9a01ea86ac83121a70fcc36450d19b1620fa867ca4b053e2952801ca2118be291263aca21112628ba0e9c8931435038607081d32196004463a900301c2074c8658011205e0e04429853f02ce0bc415582b1087a413c867872518224202867c44d00c243361028298a00703840e990cb20060042865c1b903622eaa801cc752005431e0e68060a00701fc0e9853f002a11f42be90a9205d31d637390be921b098c0f941d383a60bc40708019087a1c942278baf00be310423990c70372400c0088b6104c63144486874118ea41be5bb906ea193362c529876f14ad24360dc801107c6098c5b082f1121a31d64be8c751022214c1c08614921b1c94620904305e242dc0fa81f3102218541c0890d1cb9327e826889314aa274c64f8a50a18f310417887250c26183c0b6838d102200445b082b903e6314485dc1f5217541e683c8a48a18b286c4f78a1d14322714847c7a70385074e00c8015211e20442278baf00ba074c30750c39b962092860c2751cba283a386ca0f14021c344d550bf85720ac43b250bd9cba25e64e98a0f12f227a2847c0e108e6006421e844f175e42d402e908f00220ae43b18c5103ea42da85dcb770df942e64348802a16f2ddc39286fca11f423c85ac1b90362184a847c01500222d840b882b10c2a20540f940e181c2423c23e80810a7e005470d90a90af942ce02590b19caa270a853d0a7215f09d450490ad853e2832855c2ed2132037c1028060a15306240b850a784ea) (ReplayFast.packedGroup 6 0x186421e8725089e192489f511f85ca45ca85fc67d0025350615882ab05311a9e0298d41122211243534911886a10c42a58769217e29bc1c6861703722442353c47d08f61a9c6a08435085e10c42a58053087a1c9488f91610f8e327c1ed80130d0a141a8b0c72522c2327a8b8ca51114a29528b0c54b22c2168a49eca510d9e24f2353cd4108921a9a870c2610ed11a9e5c780531a8210c421a854b0d4e438430b514f8a0e004a870c38b102d1a9e6a0842f08f6038426e847f08fa10d421e81b90d4e42fc53787bb00251a9e0dc872521c21a9c00950f9945219bc51f4d4180a603848b88fa107ba0f6c87c86490c3210f43a190531a6e35048a7517799522b843428c3ea23f06e488f5175902e0bcc1788ca4a1f303848b886490c7e3e842bb847d00a6137421e872508e61cf41ed83dd07b20ebc16590f905ca04bc8ba9071050e08146aa839702de446287cd17704c2350487c51779cba410a8bacfa1075e0b940979071050e0e5c3008aeb0b5145ce1788208a147204c37390a2825f0b940975171972e03828b7d0bf04c21d943b484b10f9945b60da8c3ea2d73f344bc88931fb145a62ff87630a0a1f32865c54b2195459e1a58ae8a2cb205c34582e900f1432e00b84b32195458e3228060a2c306e43428b6100260ae4391515f8d0a00428aeca210a5628ba8adc2e705d232928abc32106360d740714c13943e304c5165155832e066419051538102454a8a1ca0301ea26aa869ca5b22ad0fce1f983f50d8d42661719098a14b07cc03d4fcd94023b744ed475b8b7e16c44d7433386ba4452029c0e10666014c0dc85ff22761d6c53789118a0a004a3adc33301c2014c2ff913b03721d6c7d08d410c9215dc31f86010bfa244426e8fcd0d1e340469b85050ece29f489890a69f9b06e46a087250e821a3c1f38d01229a443405c827502023f34507475b89ba2e5c795801918ae004a029c91106660384239847d08fe11ec869853f0c7e192c2bb86491f421124029875b214a1cfc8a1808100fe06d40d89141049e01e405c82e9214d450e7d0853f07ce0ae4127914306da38541fd8f22a14b18fc324853f0c321c9485281b5035606c40a38d5522aa01e405c82e922af20744bc51558d1609d450891059e2620f2852c3e7217e1b7c3a15085948a32f4517475ba2ae1d6c39f9085057245046a084b1229a0d8c6a686171e160cea842cd3307be368480090ae8eb718643ad82b91a8239a40078d370e8539a6734892c9a83097c00886e71a811d6e30c83df22a9014e7d0863f0a7e1c943a08053210a1ef41f381b10c2e1d6c88290c0a10b18fc7d0853f049e187484283fb029e35548a1807912ba42928a1d14307cd014e02987bd0f760f847bd801104ea4566171910ca2af3b6c8ab40539a66093c8ab83df0c3a42147bd83ef00a609d28abc1b5036201e417780b8a2ab34cc127914f9b42003c7345143a17e44ec03d81191026181c05c51059ace1a2c03c50a3817201e2844ca4d14b22ba44ea4e35903e283c4e98a4b1c6a27f2488c33301c213742398911037217fc342913b002630fc568844e92231514849433381c21864199863f0aee15c432490a303724224488868f01060f9c1b18b6507de11248a6831d2285244684480e1066619242bb863f09ba1864224914312220da47ee831ca113428c0dc80e1066619247d085710aee18fc30c843d0e4a414c8a7868f2112020c27b85051aaa0f9c23f861d07f64412829d0c9107a414a8a7c0e1066618fc3248fa10ae215dc29f84dd0c3210f439290e5068211248a18fdd12ba0c8c1028ca4a00b0ae4802514384ea282c5468a10a1470ccc22480e10a7e1c94324863f214615dc8889143223e0f9a8a1c4dd1fba450c8a68f18a22309d45058a1122263cda851c33308920384199863f08f611cc2b890a31f42192430c83cf087a11fc8a787410e7e0f7c8aa8e1516b644428aac2ab056201fc1e783ef07f60fd414c8f23222208144ae807aa22342bc888514f856a0ae403f83df229e1c94830873d0c3a421482183fb1e463f328a9c08307cd45462d48f0b0c2d2ece0098011001e2eca8a7c6cb0e462dda8a6c2ed05de01f28a5ca450b6a28ba8a1d11f15e2003c865511f810206c45788616927b29647988a548667038426e843d175e11cc23d8b971e56005c2a5847d127a447c32186170372450c199868f01060f9c8a4c85b16c90cce2d3881706662e8c8a3c85b1c5d450e0dc86431522152c8a1801307ce14148a28cb521e5451616590dea2870ae415a82ab0e46437c3a1511f81c2137423f847d1e562e5c23d84730c3210f4392911f03724514009914321c1451630c872522861a9a83cd07913991a9e39286a714a6414c367873d149a27545e690e5046a1bf2353c2ab0572020c0dc8619228a1a3c35388031911451615a82b90e4a19ec3918665032e064c82190e50682053c1ef8db0a2871d0489fc73f227b2ddc830511f81c2434e5cb854b175e005c865c93d0c2d418664484229fff1b1c1f988309a9f2884517889314b13226864883c927b06340d88170825f3c2419040e19a9e434c29f80e110a60eec1de8381025e0182070d0d32196353c6448fff226a14fc070872508fa11fc224807d125a418449e868f21fa1d0439f801b053e30f287ec03900fa3b1c40e881f0b720d0489f5061a26a)))) (q (q (ReplayFast.packedGroup 6 0x3a847624faf8e2202d47d78742a09b1c441299173016a413423e84732182113484d50f3814e00e2860d173175e09ac307504d8e22094c8b98d371f5e438c23e8473209a1a3a388c25322e61c44430884ca0cf27e44fe8bd313f51c461299173016a10f442983c321e5094e21e871104a6204429f854d172e113c23d8baf00ba017c23e87630ed23dfc73490671f6319fc7d850a38c5e28f2833c5450a7e14a439290669cd305c413285050c25094e734910f214619fc308847d08f6094a851c0b521461d0a6c0cd81144142f63b182b30ed1428e3888e69214619ec33e910f0e4a3ebc23e847f089a096c007801121fa3fda12dc6df0f8a46343b2825b218215f2851ce69221e183c8718bae9cb3003c6d08c3d00223962135cb97089e2ebc02e805f0c2a04ac7858d91002a169c6c4868f0ece020c1355093945e28844f58b291379422603f87cd2221421e30784b10afa438c844807f0f9941665068c7913cd39a638880b5087a1d0c7d790590c321d0c36f8725210e2ea46b38e68a0b31c4405a874308fa11cc7d7904d087a1c9482c90871a6e1a3c36f9164a10f446c13a91131e261c0282cc7110c2202d43a1847d1f5e014c392857d21c602a40d78079195a1a2c85e504d8dbe34dc2d18ae10d0e30fc7fe87650e46096c5794faf8dbe34dc5cb844f175e017c3b4812b04ca3dfa388c0b5087a3ebc3884fb18c261b040d381709f5f151429f87251e6b4144843889320993cc614f89fa9b8f260c4f04d81943a0a7c50c4b49a0b22902543cc5f13e91c4605a8053087a1c9423e8711169218648878a8704ea446c5058a0d0d9e3cc2543c7250e862ea45438e6897530b9c8274b49969240bc681857c950f44044ae47118e8610f43928b97089e2ebc02e805f0c1e1854846812b1b223c2c66280150e22081c8438fb121c902d605a80530e4a2a1c40888150a7e15142a68b97089e2ebc02f873d0ec61da46c08f7f0fd21eec0f18265175219fc8c14ba9a18e2ea420b81c517c92ea63d1835b1752283c4e18a090e5227b25d4ca5b103a27f45168a1f17522ba616c8e86950f02d4029843d0e4a3cd426e8b970aee3e8488782cb218e3f745438ae90fce10545c481a721464592574d0c7049e01e489881f5050e1d9436586fc950f13747ee873d172e3e84165910f016a014c54387e7082a10441b38918950f13747ee910f172e3e842bb8725049e2a1c25885ff0c0e2ba43b28813212644348388d55023202e488c4ae99fba096c143800f187a0c8c49088e706822ba2543cdc70ece2a1c53e911c9e6b02d43928faf025612ac5d7847d1e6a1fa43af9191218e45f42be5191839239ea8bec0df01ae3f7403090cd00f13cd605a8faf025611f42558baf0e4a44445d5857d0cfe431c06f80d71e69431e13a8a0f1386391c4ec502d87420dea7d7c0b500a61c9486387bd1f5e1eec6b2902d0022239c490881f06820d2c19e8e94a18f02d423d847308fa45f422690e30afa4234258918d231e1a3c4348e7b0c3a431a8c7c5a7014e32928c6c6e704ca1d928bec44f175e017402f860f0c2a1d8c3b38d91015e1b9c13585a701060b2485c868ea29b1b9c12f8768a223058c0b58f359e6a018287fc1c31d291ca610d8728a183018413580d500f542363078d030c29422630890e30f9202a479ac24f00f124465eb8f34816b014c21e8725016a205429f85450a9a2e5c227847b175e11f423f873d171e24426bcc815067e0cdc1ae8dfa9223017448890891af242348c590e521170d045c35089a11a19fc33e91011f3f0ce419b8039044a30fa488c61302e23c2c0d386c12222422c1b3814c816b24448b9917d08fa3b9c2278baf0c2a01746c8873d186a02d440b4ee7a05e18f4681c1b321511c4640b8711067d2446029843d0e4a3b9c488847d08f61cf4681904321ca46348444d03887a410c887867f21fe443c33f867d15e2113c68186149f2b073c73d4d0380ba3c2c8a688690592200c6b28d03067924467738053087a1c9423e847f08e61cf4488918b1f3e113482190c1103e03741a08f9512ba052c17380389f3f10f48c58b97089e2ebc02e861520863644785881f01520d040a54911887a463c2269101232224447cf9110a32310f48c88911222225746808d7d067a078418f857701be364481751918d0a1a1c2d38caf187e1a5c652518f972e113c5d7861500ba364478581b3002a169c3478083045e0cf41ad9110a31b46045d8834b139d462e82191899b62207a8c3ca43137616f450f518594220f444ff4ee78e7a3b9c434910f23053b9e23f847d087a1c946d39185169215dc849911121160d9c0a7895d1dcd46166d3844d087a1c9448891111fba0d6c5a485770639422e6aa908aa30711f423d86bea30327e46d68d8ca2ff42ac06b8038a2fb183c5a48baea2f71b3c37e5179840227aa8b9c649172d45be1648802a29b003c0b8510f8c7e2e5a844ca5913aa27fc1a590889693183c871808115e124468a682ed05de01ec03c910e8d4f1a9c3d487a7148d1a9e52487af149d03861b4831c80a7014c5a489110d4e038421e87410e7e1c9430c8d472279458633e85069693458407084dd0d4e1d040298619087a113c29f86491f421cfc130916f10261b9c5a48607072e0e6c784884121012d263b382b9228214145a4807ca2c3038426e86a70e82) (q (ReplayFast.packedGroup 6 0x18246208cf28c13103405a8d470c1135e616889fb1cee2702679c8ed1fa6311447346098e4a10f429f840d0e82439c2a6873f17ca4324112844f00be08342398baf08f6205405a80530c1205b467983928c1333cc40a8811072633f4304905f1219103605a905d081934c649088ed007600e403d807d00f2006c8208a68881b14fc5d7854d102a204405a82250e4a103462090bd124223b401d803900fa01e4820881e881b02d42068d790a7e113c02f8225041a151423e8baf08f610f43928d87210638c46984fc18dfa3044791d17913a934c640a881110d2466c6984d878a7e15342a28725226535e63a1840d816a417429f844f00be0894106873d08fa11cc5d7847b0a9a151405a8053087a1c94791854d102a20448318cf11af2361c20689d313d239dc528440d8e4a14fc2a290450a8a14fc40a87250cfa458436086bf0e2a10340e783371a56430a678c07b00fa01e48934a7ba08e28ba4bed1a5143923ae1348398844b02d402982e5044a23ac26e85771f423c24678812e91d711f4475873f044a14fc2be80b511d625f402980d701be0b94226874114f523ae23e88ea9f630b941d6907091d7089405a80530a7e15f406b80df1e3e0b94392844d1e1201841c8825d124223ac4738f2186aa207a53dcf0900c20e4412e8be4844b2e5c23e80b5175e3ca44be843d0e4a08943a0873f17ca310483747738c5e286a112c473016a014c5d78f2912fa0b9421e82250e7a29ec3b98c411af21c9482285450b461a147904d798dc6020403f816d0f960e640f487228ee724e400d892d0ee624ca53dc225089e017c02e80b500a62ebc79482e51af20eb41c88a7b00f609b253dc2e5075a0e4479481e314f53c8617286e30022098c1cc8609102d35e605a8baf1c62467479487251a6e310447e90ea844b02d45d78725044a10f4794844f2272310402e90bb14f534c6008890d1b520aa440149978c120e62112c0b512fa014c5d78f2905ca10f4392919d1c623c8c85d822510221ba430781ed0cfa3c847cf833f06ba265a112c725087a02d40298baf12fa3ca4227919d0e8611ec791805d08e638c48ce8f2905ca1c94698860f0cfa44cc008890d044a3c82698c7251e5246741728f2122ae35e46984f21a0863c844498a27138e28a47a289f09e4328644e28a1b1e8a27ba6bcd19d05ca3ec43048f211af13ec671886130d7e0e1c3f381f322c24432791cc41226538c60b6867f0c25243648680109b0f096c386912694f70b941d68fc0816f1d8c85e87cc816b02d405b917314f502de05a873f016d32ee13a913122ce270c73b89d8932f438c08a40b7816a1d0405b424f8106361a05bc997214e02dc22680b506d23f744ae824f0aee3e84191820517cb01ec03e80791cb1093e05b847d0a7e15f48d680b7089a11f429f857d01be018406b8473132e421c127868b231d093e6808d89049d265e05a873f132d29f61158336932f02d43a080b5016e1764887847b132e219c35e86c9039e09aa4cbc0b5016e176445480d70a7e443c22691ad209a3ec4345807b1cb102de05a87410e7e02dc85380b7016a1cfc3a0847d08f62e5c43386c9039e2d9c135c9111c6246cc65d40b7816a1cfc3a0847f08fa113c02e8473175e2e5c0298725230a265c408860f0c2a09ac05b8d90932f10f402f805d175e265c1b48cc514fa0c6c10381e30ed241ba53ec39b14fa432441f912e94fb0da464290bd0ed215142a68a7d1e462f924cbc369175e10f459382e3106a438c5de9121132e0c6c6c4839b0ec643448735185a30a02d28dac1e7040d461623e8ec89c63244452689d513d627fc8c28e30a3673b744f189bf134e275c8d8c21b06920f4419351af937e2d744eb51ad8a7e42348178af1235702048544c85a17a3a8c6424f2386d22cb42038f2321c6053265dccbb13b14456171835f222a205c0f38958a353428c50c51a781ce28ba8d2ca570c5e2902851d0a31499468e190831b06d6038a662c8150c2a04ac66251a1820a30fa8cfc9c7112627128cec5450cf6183a4cbc2e31c86265a8cdc67d0d7d46662ed8f1ea32f309461f833ca32b260c4f1519386820c8a8bec54508f611cc23e867b0d8216a40e68f0b0c21459e5068edd13cd44c65058edd13c9444e0578038a22309d4503510d844a3092582c545160944065088a070c5e2802871c1b721c543f64fa866f13e1438e0d78612a18319fc30981a70d89429606d857c9d4712c4751509b858a0a62844c8e91242239c8b389349f5f09947d7504d9f6219fc84486109f6312c433e860e9f5f1d946b290a50f993dee5138bb913693a865148e69977226da388c815067e3094388803a9c0f285c51289e1165226ca695c75b145a287c2d989ba8eb71d6c50985b913590a961bd8379054a0952628ca0301ce31e248ec18b1a551c4640a8225067d1c3640a8da921ad094e0ca891c828f072c0a3414f9c0e2632073ca250c5e284a05ac25322e602d429f854d109a214c227847b175e017423e847f0e223ec41e18401080e039c0a782750e1a2762388c0b50a7e113c02f805d175e1534408825322e61c443b187691cd23dfa356c2d913f9096e6188c51173102d61299173016a02040958af10956426a05ac0b50e86094c8b98faf10a61c4482690e3109a1ab4454908d0956368c33e839b04b6003c7bd8e171d8e) (ReplayFast.packedGroup 6 0x27e2553cf71154e2a425d3c9d114ae28345d389e69e6b3f0c1ca4d898fee36245c5c85b171536265e987f7028e13740299051049e3cd42278f2b0cca006439f805b1b1245a41368b571f593cd682881471f42112479a5053882a20a42074f35828e18040298f34a0a32f4c3fb81470bfe186421e8725221e10d47de90bd227d3cd605a83bd05460bcc6804bd38e821fde83781470fee3cd432188d3087a1c94828917118be29045e98a3e9e6b2e3c3fb4aa787762a9a609c61914b610f4392881d182538c662289e88fef41bc0a38619087a414c0a384dd11a638c43328199032e016c83787f700321804029843d0e4a1cf41038f35218e464c8724f358c3232041c982eb210239745468a509c63234c837843d0e4a19ec79a81470d521fdc469861900a61c9433d867f1a9e21041cd8e30a1372a344f2506f8fee10d40a385ff087a1c9485e8fbd1fa6234c8375087903e304a837ca5b0c3220745218a1f182e28b2469c4490fef051c02980b509ba113c300847d0bfa3e8431f83bd05460bcc87643bd85e209741cc4147877a005c2a58431086a051c42986150256205c1c288d2828f1fdc1de8431086a103486e81469f5b1c9421e90e700323eb439f822f18a642ba7e9c6850d0e004a7e0c5050f953ef633e867f00253ece17288169f5f27d431789ee8ee71dcc51f4fad886a10bc00c8909087a3dc6392906e9deb0b941d683691d530e4415384108c173f0c30580609d470b2420a47f78e82051e1de84310a96051c30744d18fee1b020a3c3bd0862152c00b84d1028e185409590d89b23317c4e54bd193de2f444d64147877a10c42a5861509a210d4206908d0256014c75180171b22061c02d88d3086a10bc00c843d0e4a1d0c103847d08fe11240a3917d10d610541288fe90e45051e8b8916b028e0d6c1914ea380a60ef42688431086a10342a58615002e36440c3812b11a610f43928e311dea1cf4863835b06ce462a718c8690cfa10541648012828f40f40a3918889a30ef422384d091db276c10089c491d3214c2258fbc89a30ef4218854b0c2a059c2688fbd10a51fe647687f889a30ef42188435081a152c30a81670256134422484470e4a10f48778013086a014c030825911d20b94673cf0907212aa630588eda23e0e42474c54b003208246438e5d14b2294450f8a550ee220f431783af0c1642fc52147e9875e182e12c909a89a30ef42188435081a152c09586150e7a059c26884471f8513460298fc1087a1c9482182e50722111c00c872500c2096400986850892438a211c4f70a0a200a206c54b02563a8c85e8012877b1fa420680b5044a10f41de88e90736108c89b90eb1552413c1dd874121a24202211c7e9016a351c05a840d0fd223a41de8c1f0c2a0e141cd84d1209e10f439288ed16ee434421144d1983e134430548e9877a1fa420680b5044a014c42988e9226e43ac1788fb291d3307c095843d0e4a1d0430582f119fa0e4413181f100221404282872316ee0dfc211460b983e3ca475444d18e763ca439286e911ea23a44738c8719a224d21dec7e9081a02d430583bd1536183c3088fd7210e2aa40b6838705261d0425880b509a21b9c7188fae89a31d04258807b22823eb43b243bd8c161fa420680b500a6339c7b883bd07762134030882710b213448784f7191da182c02980b519ce10347b88f29224a3eb636f8be49ee3014c05a8ce70fd2103427e8ccd0e7e2fec40b460b8fd2103405a805319d6214c3058a9b1fae01ec03e826122822d3a387c38f0ed1182e4768053016a33ac3f4840d0c163ca430a8be50dbe1c3c3b4460b8c160e4c39f82f317c923b63a087e9a21a3f4c20680b5044a014c39287e919ce23b47b890c3199a3ca430a807b00fa0e1c3e687669ee33f4c4768053016a44343f48ce71ee233344298f2917c93dc6886840d1d463f4c4768053016a1fa467382250e4a3dc2476cfad00a602d488687e919ce1034112872511d9339e620860b11d523b68908813199a3ca449088ed007600e419f8ce712693336409860b1999448689284d1224a182c823839904c20ec40304fada21a02d40298fad19d70bc467550e3a25220727d6c47308fa1fa4886840d016a089402987251f5a13443058baf07260e542be82f304c2463c6808061039a39ea861d12509a2449430588eb1d462fec1cc826104ce01840ca90e3224244d25fdc2f3070601ec5fd4f71816e182c1c982f31ee2430c4904fad9e5204ac7d689211c8e23b2823c2f305d6411a892c615070e1da2475c2f111d544860db80b88fd3443405a840d1fae09847e980530e860ebc1c88b4f223e1fa414c510da21a417405a510d844a3f4c7e0cb77087a1c947e050ef8d0a4492875c60f0c2213440b38060a1c7248447690c3903e418e01c803b06820d1c19e89349fa702d40298fd31a6e23f483182f104d2004485dc16d0731421e20680b51fae0eec42950639fa602d436f840d044a1c94831908385e6205a831c92111da391c47350479cba24827e9c73d081a02d47e9902f02de4154823505f8f4e1f52826c5010a0a1c8a823c43d21dd3f4e20680b5044a10f4392844f175e017c794812b0c1e08348778fd3208b0bc47184fd38d0a19f482e90449c631b8c4868d87844e0042679c25d03e518261788cf0881b02d4112843d0a7e1534206873f175e))) (q (q (ReplayFast.packedGroup 6 0x7342404f3984c2018271dc78d095619042714c33806a00cc3854371875230ca11ac72506e208d471d89cf0e4a207c1a0834b06aa27e44db82e320a2421c71e4c558c663ce223dc53f0bae11ea112c725087a31541124e3b9c76273a4bfc28712fd38ee50d881d103e41bc0e985ad0b7e0d2c2a289b71c9a27e257dc005042a11643854ab188861e1c37c423586e21c9411a89cd15622e3c5264ab197622a3421e881d103e15741aa8a1920a226d211ac3710e4a17b43d7823511f625cc57d8185171e27520c2ca8d1e6e2ec40628ab1099209f40c284eb1c7622ea830c9c70cde272a625cc0b102a312a11ac81f171e2ddc1aa8bcd046a3cdc37e912f137a10f48289060a10f3f7426f8224982321a45c2c1cf17092bde1d98854919f14941bfc5cb0d7d0dc65c7872518221c941b89089210e15445bb85ed0f5e0dfc79b8af7151a031455884c904fa061420f88bf118a233c026806711750dc61b889e51caa273a848c8690a4a172c33d861d0ff21afa844c9cf1c8e27921b8c371210f273472a89e286e31ebc72e8b770eee0dfc79b8a8d018a23b41cd874d0aae092440782cf05fa0dc44ec83d9072141e61008f3698972a346258ab08343068467a506f83a6286c33d8c5f147d41861ad89d5200631d41aa8fdf1379415e8008338a0a3177c5325047820200e2821c5ad14b629946aa41d383a628a2814c6d70e0d299629f8a64a01716ac23b85a499e714fc06f8cf286ef0e8416983769f5b0d441aa89a69ee314fc31f91989e773f0c7634f1b9f863c6c3ac84b3072e362417890889e373ca430a88150a9614fc2a2839704d244ca783c3af05160e42763c2eb20153a8e7d08baa895b0e2c25686169c630f941f1801085770bc41cc82bb02da00426c4c2f31e75353e2a58d31896610ec3b18503016d33ce7d0858099cf117c21d4c9f8a9618443078167094e0182625c6190922183a609c16f15360a8c1c986171f421fe40cc84d30cc930464ea8e4713d512063fc848097a70ebc67e8cf2880f1afc20386c089031b1424086c297670d9c8144b05801e3b1a553c54b0a9a01e249ec2eb1e0d1fe632091628fef12c43dd87628bfb0f6c751447b8c7e15e2239c2a31f410b1e25680128533017c78d428999020e5c158826c84631874030417194962bec5284053844a1cfc029414786d2256205ac54b002605b430b4053844a051c118864909ba1cf43218289016a10bc327854b0bfa10c430b8f0b002e05c45828a5b034e2a4430c8053087a1c9464f90d31506368c142840f0682421a144c1470462192454882250bfa1374029843d0e4a339c2398baf1e56438423e873d0b46327a118c2250bfa051c26e861900a611cc11880b5002e152c2188617031a3c2c0b88061034e2c1414c8a830e7a0a2414284490e4a353c8b5840f06ce34ac6389056853311cc2a584310c2e0634785801702e22c14224843d0e4a1cf464f4231828e13742fe80530e4a0b1c29f85771f422ecc23d84310c0e0a8c14c8813046111ee163853f044a17f40a384dd00a63e842bb8bb3087a185c0b7847b0fee204c21a86e31a611fde3928c8721c2397449e447b8e7a0892163c14709ba11cc11285fd0c321c945d78f2b089e11f439e854b0b46369c6a7864500c24384644423184c21fda112c231171608945d7814709ba113c2a585fd0462193c163864308e611f48a88c12858f1d0c1128baf028e1374227854b0bfa08c430b816d15220eec23d847300a60b1c4274729949638c44e942c78fce2a9c3fc4231858e08940a384dd0462113c2a5801708fa11ec5d785fd1b4e185c3228171034e219c36342c7844a051c26e82310e82113c2a58f2b175e17f430c843d0e4a369c322806121c244f2118c14709ba0894227854b0bfa369c3228baf0c2e005c23e847b046205c40d386c710d21d0a118c14709ba0894227854b0bfa369c3228061175e3cac30c843d0e4a43845bb90610462051c26e82251e562ebc227854b0bfa369c322806121c211ec029843d0e4a3f0c1658869217210443d182c706b6353c8c08bd3145a271c3948a2697a72ec45e942c79822353a118c14709ba08947958baf089e152c2fe8da70c8a01848708b7708fa11cc30c8053087a1c9462585a920c2152c30b8aeb00321c941189043058e1f9c5c2813117663972693c9c7144e28a44f8821b213d339e40a860505452fee35d8414877b271410d89ee858f152c30b816d058e0ef4693801297a7074c52843bd8a3a4582163c7fb058e453a112c225089202d2112c147044a192430c8053087a1c9489e8fa1077a098454142258e8208925d9c12f05ca0a1c6734225828e192430c8053087a1c941128449016a44f41dec6491f420ef440986e7054605bc5f243bda1c2098430384b1077a0a8c5fd8394954f09648a74225844a14fc2fe81470ae24242469c03d007216a214cc617077a0a8c1799116844b11240a3863f0c923e8432584dd00a610f439280b5044a3f0c14c88d307260e440b7825d2232356449048d3a23e0bc4179860b00fa420403c8bb285333f0c1308ceb04120a623fbcfa10ed2181c1de904705450a661658fc3053117f63fb81470c0217fc2fe84dd00a610f43928bd31b1219ec342868711a611f4239873f0b4e3cac61f80b7154e338c65d82e320fe2ddc35390790df2333c3b789cf0436) (ReplayFast.packedGroup 6 0x47e324853f10a221341dc8da309be1354846811e9173379c22c48b5917222d202cc6cd00b1434e547885080b32b1402c86f8a19b28b4858c52b1bc1427e6e2902ea12317042df8a16a0df36e429384f90ec5410e0db868ea04b05bc03e42258a7e192411285789fa3224c4ee4f778f22214a7acca411e73317c50e4f2181763e7278dc54505c6434c7264929907e0bf44944ec59f263e82760c5d3203e3b04224915a9d83407c6c8902520e101a603487429cfb29245268a19214631c20c7c18f03220c72732cce522b538ee320851f0d7d38d650e829f144136de515829f145d36462ef8f1e88431e342104d3385e20e5a673c1b91cf930d6158839298270b243de8f58981f183c6078612980b09641c84c018d5e073c7e84b25802636da57dcfc307b6105253fce65101d237600a80e2919b30d484147f794060b4c4ee47ef85d60f643cdcfc31e710c0618085688e5314fc2bc457b9b2e2f2223dc6e509662532210c4ab188105c61798c13180a003a038c197064501a60348a4b13a601c43b687ef02e21e5c3ca8a9115aa27a46d1885082e301a439285ed14b205c4034847b141e296403887f30fde1db4392878f17d610845218275165e33cc50f442193a6292c0e68421078221f420c841506820f3c71a447b80d2296439285ed02e201a4038876d13a6292c3c78beb0f1a11ec679842088f729643b68a1f08f61c943fc8f1a88f72cbc521418595220b2c8184071971e01a439285ed14b201c40b8ca4b14a21ebc4ce8927030a05c2210cad513d101c60348a5900a6274c03889e9040211ec29f8421141e09d41d082d30bae18fc760857a884301a403889d313d211ec6c8855114b2292c366899d124e1c947628fc314861ca43368d151086013446284450842203c16782d11e720f644fe447b80d201c452c80531496267449387d1143e11ec5218275141e3ddc2298ce70a8a08d449086718a8a05bc1798c13164a0e643438267001d144637382f10f3511ee03880691496287c52c86cd13a61c9423d8a2d0a5619b455889e914961b344ce8967124e35c4407872905ae0dc453f447b90d2149433d85cb212234cc36387bd03922c12229cc4119d612ac7e1424b85e6304a038c06914b2014c52586cd13a626744b389270fa21c94125905108f626ec5218071141e114c3388a2d1aaa19b484487b30fe23154026887f11ba14423f8c7b508ae1c1a288ca710a223002338cd911fba14fc2e2823501fe15fc7d080d705961fc4490445388f614fc33390650b8a08d42bf80d70d16234a038cd9105ca3c2484f8f2109621eec0389108849701a452c805314961b344e9899d124e1f443928a1f1c76290c3fb8a0f0ce2092c673866d0d9a2ac431782f7133a259c49387d10b0a151411a86870d0a2c143de918d124202643d9804d10f222045e488cd11ba225457d87b50db2114a57dc6cd15f6144443a8e390d3211042de80cb0ad5092e521899d124e1f441258ce780de28b2125c66d0d9a2ac43e885851a66339c12587b516ba333c4fe820f1fb70b8c1ad83368497290c33686cd156218bc4ce89270f6601345e488cd11ba092a673c585148618bc4ce89270f6601345e488cd11ba092c3da8b5d200227f2125ca4312ce249c57d85111c721a64407824b0d5919c60348a4b13a6296450f86cd1c76290c33687f7141e1c94558899d12ce249c3388673211229c43d9887e8fef0b941d68f77213e29e41c884ab19ce05b413386e50fee004a7bbca43143e29644ce89270fa23c8425887bb00de31048848767145a0a647bb8b249e430f6c1ee8b049a671eec28d84631a6538ee29288691c7619fc33e8b050f7a45ba71dc5251c763f744348725090241bc16587a30f761ef458281c910fa2d744fe4ce7988205bc49049719f423f6a3f8c25f219908d637284b319cd01a611a80691b2225c43c787ef0fe22fac7d08f2119e609d47d087251e3642c44ec4f1b82ce0ec47638f1a99e73e8429f8cf301be43ea790c5d70d92063c454497180d21c944b889cd1e42391c4f14f2180a61c948288f21136925c6392823500d236440298ec52086272c4b8827513863f0c72e83d905d63ce24b8d05112e22692821c725046a01a46c88ec5208609d440e881f1cba0d447d68d53218f37344ec50438e4a014c29f9051103a207c2d69043068236c42bf895d05c642ac6bf8ca4a13f0b947848f389d8b014c23d4d918f1a12ac290844d0c8e138a038cfa104c201c43b346eb801e3b12038c607072d01a611a872500d227146c889c50e4a149471d881d233e16b42df867b213d01a6375872500d232441a0834b06a20d544f789db135a207417185ad14b6390c863807080d31bac3928c9106820d2c1a88355103a317c52d89e113ea26cc03482e321a7390c863c68520011e1631c87848dd708d439285251c7632441a0834b06a20d5437590c70cf619fc33e90d2a1b3224c4c246eb93b626b437588691fba073c73d841905961fe2869c869103a224c69589f113ba3fdc0e783df1fba104a863c5251c761c9440e85ad213d430e3de82c907b63d6420a4f3987260e440b38f389c771e340298e3a80d327d403489b2a17f0d6c171846308be40046578f9ea13f1494434906f1ece1b1c3dd87bd0392378a844c2190f6e333a843c4cd0df141be292886909021e3c30e448180c2)) (q (ReplayFast.packedGroup 6 0x2e3c02590951402281c8808af9135643d61b685e90339433e432874115d942260fe8a4b0d9a4222866d0b1143d071e2f281c70d8542260fe8e6b943e43345074b7b8a422dea064c0c90c62159a6eecddd0f0221fc73580c90acd1e063c08203158924a60118928a04730fc81148e190b22382745c0151d15182617986089dcf192477350418d26012a7cec1b91f39212e4258d469dff0f0477f502d90ba249460e8516825316bc09446959ca61a5259dc7db167505c60b7817099a7394c6694e07a092381a811cc25208123862ec88e09a93115c6a44e8b85de3a2a600c6b31801406e1ad91208c13204c3044ea987b63aa2144c2e505112f4e1788bd29dcf3b9c39450078a7a441a7f3c54522a139660098e589f3b01fc80d484b90963f9a7c8c05f1f393bfe02d8f909cff0d8c77f4deb85ca37aa609c0131cfd1ad635a8c129deb0f6c77a4fdf8e5642227c3c57723593e060dc90ce921b0bc44864f7b88c6401a7b9c35d1fbd3da600c8f869ec321a47b04d6385a6358a732c8151cc93c6e1ae8f1a9d8314f47604cf380b633ca11ac54b04693c863cb91449e030b4c8164bff8dc62ffa6fdc53d1ed129de2c290228b9f173c53b4d838a7e3e0268ec22b1b05322e3738d1c8e531924394470d90221c3245dc35b21e9167e0418f72897b12f445d44718b3e37ea01fc297007d027604e82a483fb07f44988470981f2ddc4074bf99ef627da5a5ca41213a28ac4dc83f7191627ea58fc4d50f3911c6238885b03f92c361b28b1e88e307f41888bf915da2c340fe831118fa20bc4268851052e152c2a2918519261e7455584df09b6303c040847106da3c02586d18506222c345a58cba961b07f4548864d0c324614188912b161a41248628b770d4e44d4295880f0ace0b3c790512ba30a0c44586912aa30b2e3c0fe4f459e8a28f28c0c9e1134e3bb44eb517d9402281c5019095135627b43378c2299ef33dc50941a18ee206828bcc72f139545ce5098d35a09234d2436c53710d91d1e3378746a2e346a463c516f8436024289aca271456271c3978d269da72be44ec4e3381a20c726fcd04914f63b4c703426b90ce179c71941fd83fa219c1888aed03fa219c6fc83110bc620dc1b4836d04d541661af882ea0a324444074f3d88a214242424df983fa209e4318f3c83fb07f47208df903fa41440fe882716932d245224e4186d2429a6fcc1fd1cf9232e6389058904f209c4658a11144228bc52b86cd0a56203c6068b6b05b244d246cc923133201ba465c1fd20b5209e1888afc83fb0c44432882711960d041b1836d22ae07f45228a071bf227820fecb0d11b207f43178e40a2d714ac37748cb8622232a071c0a90312038a8b1c72b1e6d2a7e167880d153e0c72574c6cd15d13d164e58a3f1e8a27d28b0c4e109b2201a0fec1fd145d456e50b912993c2289461489b29c83236413a909513b22be44d541fd922207f246cc2751401209e56d831180d20c44720853f11b21924413857d175615e40c480530f2246b2745c10f1e1d390603483111c8221645fcc643109a2fe43218e8b16022aac26d90c1181d390603491291c821d0413a89c313da455c6fa9166a25344a472080690622453c42c85e316c9455e13a8a08a29f24c43e891399eba09d48988e77138544a672080690e82459a7c9c93116ed3906034831118972e2c42d83691d160f0c5718a911c8202ae14a8f9301560c6a3d7c6cd17b90c4689487af14120c4476e89e286231ebc526912900d244e43928311148e1a9c1b48c4a815702ac07151398f5e44e44f187af141244a476e5139a2721ebc8948e7ca27b0d0c1a789a8a197014c2bc47afa2521ebc828d167053e446a6a7c7a914ad319627087a092bb3c8c56247af8f5e44a44ae8725062244f48394311a25214fc1888053089a11243d08297052a31943458be4862344a403485dd20a214fc2bf80d70af23e848a6868b17ca1b946bf90cb0966353c18883130c2e0a44670840e92bb01a43d7912905c60d7c29f913f0f32014c2ee90510af215fc4ae864721563c3c41a8115217e3ee241ac2e300fe0f841178834a29b14fc31f85d90af144fe29f9118a1ef004487b5133959a083c54447af8f5e44a452b91330f52151403485d10b461144711500ba1e625623d7d1292266402c39287af227b0a7c83e47afa252402c3d78068a017151403485d10b46117c732900b0d1643cc0a351399d5e01a23d7c7250f5d44ce0348eaf225201a4392913313aa1b345228a570f5230345b58b5d226b03ac1078acd13fd44ce894905a8f5f0d7c14f87af149d416e6db8e35053e248c4cc905aa2531d04034512583c200ea460c8c1138d448617190011f3d44661af868b05c6445440b8f0f0dca43ca3d7c7af1895443e2d88a1ca21b0d0c4f4510981ea0d2419546039522180c3c9914c9d0f3a1c51650fb89fe12da878ca29152e26da3d2ca270f4a28aa877c9f513de275c57c89a8a10f13248434bf38d9a278a057c0af17e6185c875c4d30c21439e14c861098a331444ee50e589622532871c1ab036a053245ac8b5058539fe00780111cfd437684e8bdd13f5379e02e84e1181d092e2a6824a97a3134c30b43bd94320ef45e84601944216c451744738c0211ca3b9c77314a530660e686c4881b1b94259840c8207040c01c4129825230621e3cbf1078d) (ReplayFast.packedGroup 6 0xe8c3178e6b17ba14bc590856d1866053c265887f1792232471c821d19de1c2c3da8458932b29344ea89ff1a9e305221cc81305d210e45f248cd9cb20f7c657869717ca303437284398966321477c8cc5046b017402d87a0815f03ec05786870d0a174411a8ea1087215147e78d81169243244668e5907b61f1c392882d106610041b6905b05e237a23e3cb2f225d0aee2008c34815f03ec2e88ea1046a10e42a28ddd0b4616941b690f5020e118c22f80af187e1f1c5f283db04c60bc41c885451062205c20281ed057503a6179816f001e02e461a819501d1222e48f895f132a222a338c03d007216aa11ac0fb1f9e03ec7508171218a17442a28ed921da3f4c60686e5096608d485e82e5087a36045a4876d165e42020b8c5d10a8a168c2d2846308be3b642a288d321e619c41ed8170a18b1a1c342867107b6003a750c43901f6151442d8931109638bc46683dd07b6174482d915f1d41428e040807f02da01e405a826d09a63cd221cc3d910960bac1b180fb1c863d7c0fb820f195e151464381ed17f208bc606843905520abc1c883990736338420b88651692174421a8725225a41aa425c85b10962fc2611c10906ca308c7214c35986a0e5a850c77713c942260888c3ea0b732940898b22a053210441f87770ee53b661788ed89bbb15142d185a51bba118c8144f1b891a122c26b852688f317442a2810906ca13c478d84790b4d3c6e78d810906ca3a2c850503195aa270a814caeb1e5b185c79686109edb294c7a2c9eb14ae39dc4ea4ea18a8a16946ee8aeb0226185c30880811e5910d624584351b1d39fe4fc876f13f537762a285a30b4a10dc57586169b830a4c1064c2396c20cea5fcc03900760cea0decddd21c103ee0de881901f6308c6e089dd05ca35141d6836917f20c726e0c1bd1846289c3668a13219e27c416889c704021cac1a18a7e984706f4513881901f628ac6db8b9110b624c45c58bf114522a44148903113e20ef666889c6837b0ef41b4881901f60b941d6831d037a35145fcd0f501c625fc1cb48d990ca2bb21dec1bd171e433c1de8a19147a278c52691a913ee14ac2d7905a877b06f486788d913b627144f7834305a243d41de48d9837a433c29588d913c237044fa48d9837a433c5c78c2321ea4604366862f0a56203c16890ee837b06f41b4881901f60b941d6831d0176312c6a28bf911b20f644bf839097f336045a485af2352300a46cc1bd189636045a485af06d2206407d82e5075a0c7405d8bed037a312c52b89ff1a9e1c9c60a89d4837b23640de90c9169236045978f6c837b236440c80fb10b62e2c5f88a91052240c47a2881901f6216c5f88b8b15220a4481888d9218a206407d885b17e22e2c5488291206223642d7852b10b62fc430c866f037a0db45fc836d0cde16bc295902900a239fc7508b4a837b16bc42d8bf10c320ecc20c81bd205319bc34d48d992622d246c08f6d103203ec814862f0a5616bc46c89e313ee416e16886ee91b30a7c46c502992622d241b1899316613db66c08b49149a27ac49589a112d6295c6a780c913a934c625890e90c29308e295907b13fe308c8444ca1901e15942208ca0985f30bc4ac442185ca1b9c1348d311eda1eec008816d072e108478441c3949a27540e189fe9a631ef41338f6c990b152c2598c851a6242f48b48da69f273c24030816705113a86750908f1349377630383948f032ee44de4631854609b20fbc2eb066d03de22a902881931c9c2d7866f0a56163422a84570f0207dc6ee80c90aaa3f7c36c888114e203dc43a41c18c62070434d4f5b93c63d6c4f54f31896602d2782c4b30ed53be614c8c649be3215c758864d0c9e3efc5bc884e981b1b9466a4ae983fa19fc33e8df118960da44338667181a39645748a19144e29344fb8a490a561df4611883f136a0e6c0e784190556104a574cc4b1b6e39ac5748e349cd73cc44ff4df186d2219c5b382e320020cdc3578ef9232d2dc60fe89dd13c619f45b889e7053e27ac49885e316ce436a606c1fd0cfa2f5e3a088630bc6149441b8f051be12a863a0905881f703ec52586cd01f6283c5eb89e9145a287c2958a5b14962f744fe82e306b62a8452c8b8f078622ec52f831b017607d45628bef0acd2a865168a43133a249c037c29f00dd03ee5eb80fb1012202c7c98aa1147a286451390a3149a16bc3774aa197ae1b3407dc0fb1432289c4f1852b18962a848678e7c954339ac50440fb9eba312c85880fb20b6291452b8d4f181a03ac566820f224103ee62590b103fa199c8838a2f1442291449589a114ae353c4ff852b0b5e3524606858d01f603e422a8aa122431c2439789d4a20f42c482dcc4b20b542c63a08adaa11343d44de4e6b97ba27da628c80f18562a7a5ebc4e914961b3473584e9a11213a45eb8c510d9a28225ebc4e9216242542f18b6717ae203a858d08909d2314633e8edd16e343d43a08ad98bc614947af8df0921f218c3a0852516e113a62748f930d9a28248b88a4c917326f44a889fe89d313a45138a190a56378450444e985ee441c56c8a03121e253c5098a2b0f523784298852f18a228bc5c58b910eda2dac65987d300ee13a445c4ad9a20e4484858912b228a24c442d8e8d17ae2b628a2d0ad142144ae50682f71356453c503852b22022be2858d0b12243441c17b8fcca20f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e662cd846d22e92dc6347901503f918c6318839896d31f14133876b168212cc01e4aa98cfe3ef4007843894f70ab4154871c8d571aac358882c92670abc159871c89eb218c39d8eb687ff09843c78764805b00b40dec0e50083219c006402d81ca00b46f881bd10221b8c36f83ff02de2a6c27a86170532020c251804089eb05bc5548a9a837b0394016873b037a2e7c499808109e91c36510820d948a16bc51741bd81ca00b439d84e912661efc0b8871b0c2e11ac81240418cca09b40cc8d88805b0834016881101ca1b8c370807d02de185c27d8db918022a6a016c20d005a03940de870d07b22da439f80e50a8a14a4041808118f607846a28465170213e4020843d092e412453d9093190a381c6fc866f22e52c0e2588b0296d306f4178904f01c92c0e3e18ab68e1b06f417888171896181438649af89fe13ec5ff470d85e219345488fbf095b09741cb41bd805a083487481bd102e12b403e420d81ca083449988110dbe1c344d7816f15532f4464a4933805a03941ee824b0e7e0392274c54b0a9a10e2125c1fd16c22abc38e420d81ca1cfc072820d0dbe1b8c37089af0c9a2e5c274420d81ca1cfc01680e5041a0bc4827824b12121c741ee8b6092130ae43e546718f4e320a125c2f11f16180c1348853072e059c3c8420d837a08342a5893119e108360de8817190e0e2c30b893119e210dc48482b9056a1c8a0dec54d210500b6072802d0e7637c4125820d0a8a19c45ac9055037908360168df10496039439d83ff16d2083227ac7bf17010ffe37086e309ea24cc49c8f4f125908366f8824b01ca1cec43281bd05e22e7c008816d07262bb4417836d07fe3df20decdf10496039439d81bd0872152c1068299214611840fe4439807600f438f420d8c1e18440b681fd086e00f20dec24b08722dc43dc8beb18622e640b390d7160500b6072884b04961c34106802d037a2aa45eb873f18f52f5e00c8b9719fa3f0c26c8ae988ca0102554c70d01ca43a46788da714eb11ac53a470d95520392016c20d01ca1c34574873f05e200b40724ae98e1a0394425824b19e21cfc563c46115d11c3610680e510963be439f8b70841b039454d8c4b135e08345eb82c719e21cfc63d912519fa35141cd90c90e1a40a47a2470d94a61dcc41e420d9536039463f88150a962b1c678873f0c161f2c38682b307220eb41d7820c990b3ebc87748b9a0f622e45174bcb9796286a563cc7f18962a6c072843915b2152c07290d7007a2e648a08ac698ff2a6c072861102da31fc8938c850c12413c6784bcb947e2f2c5144c85932a312c64f83af0722447c3cc87e898ff2a6c0728c9b1fae0ebc675803b007a2e6403d91410e3d312e42d8bf08ce31b84371867098032e5c02041bd9a6e06f477c42c7810602042a582c70c1d2f5e54d87c31936144403e4aa990221b843718da71bca2aa2016c8170c16181401687ca96e3092c21c88fd0026004401e8ac695d31c7c38d82b70f952b6628887c500212b1e809825a955300f402049af81ca1b7c37186e110222a6c3079137007a36e4020495d88c23da2484c7cb1211233650e87a71435182e38e822703d242ec7d144e98a4e325401e8037091106f63268fbf1522193c3c882610379120657c89ae83fb1c7c6b2871a82e313fc27d871a81f73f0c20940e5815e039433d85cd03fa03ec4338e2f16ce05c46ee4453879e0ca2072c0af1032039427481fd16e219f46258bd715d22332072c0af01ca43d43a08ad90cfa209a072c0af10ce03941728d45075a0da477a817d08320c744bf81cf01c60e5a072c0af10ce34fc2f180e507ba0f6c72c867d0a323ffa072c0af090219fc43385e3109619f472c84530f32432441688310e4a014c1b6895d1ebe186455482f105e6447c0728be51956182c0e68f02955319f45548d951e7e3352554cc01090e147c7e18afb111b0a9c1c84481815e178c4338e3b1f86212c12584530f3243245b3882d10621c94240836d12ba045c30c8cdf0d7e146472c89951551158e38889bc88a702bc43385e31096321463f867d1cb2099c229876d1682199c75e872516ce3d6c6c0883106da3d7c4ae861919de204c40a82f117ca12cc30a876b070a0ab4829856308a2300421e90810e2222343e345639eb611e42b187110f8e03d429585968ac742044ea8f230ac62b1a677c79b181a147c26f8e9288a72d042298a8317c931fe0578ebd0e4a178c433884b049638ec7e1879b19d62f9464d8c7f0c321db44aec83d12ba2932655c51f094e138a642c67f08712d061798b4096430b4454a49959536098c12c8c9f00f523368a28a088ee31dc482f48c990ce2d9c1ec83630d5e105c0fb82a9232d1f1e6db8a268e2326d414f89b88adb152c87480390e2111e673589f6887310e40b6824b11d601e221cc07f01023cc207dc8591a7d02be07d80af03fa1a1c3428545087217447e7856d1b0239645a490c90f323904419872500a61f1c23c8e8b07be3d7c34b8be508be121c6dc852709b201746b6456d81f63f3c2e880af0872216c6258b65105a1c9413a913122ae270c66889ec887303ec05781fd0d0e1a1433385450b0a24c42e88fcf1b022d2472088cd10661c9485389950d1610e4606881712b22f9436580bb231e0344228856d0b7a26d465589b88adb36045a4862f1cfa210441e90ad074a) (q (ReplayFast.packedGroup 6 0x2412596cb2d14ae187c171836512b202ec06e8bcf14392cb66a78a4f05c60d942c285ed0bd22cb45d291191ada28742a7861b0b5e30ba6b6ce3f01ba21246d18d5f889a160a6a7c5e9165a0b8c1b288330e4a302c42d8a5699bf25fc18d44b7940627b44ec8cfb135505c60b884b6997b204c40a843a990703440a04c4d8efa33e25e5cbcb141d2e86270865e951329545258a8914a1117622e8486968314b42958a2294c3147c2438b970d81144e23285130911232600b811a8e5b3cdc0fd877b0d9e2a34062908705fa0ea440788811c3a18ea31ec4f90a0a1b1a264c3c310b6213a1e3c6571b450d3609985a8853b083c390427b8e5a16ec53041d383a629444fe8a590d9e09ec33d864310c20f1c5168ae3143e14ac62389e884f7294452a86cf13fa259c49385ed148609ec50f82dd190a1e9c55a8c830ede1b3c3e988a50df6142c22084bd03ae375a13dca5114aa17b4642855114861e9c641876f0fa6142c26488a483a717b40e98a5314ae232413d41d383a60a7452f834d1eb20d3452f85ed04f6286c6268a3e869b297c29f86490c7a27ec1a6881e8c7b297c2f6827b13f23b5c4e741d38cf6190c4308ae3078e074c4fd8a1d1456337c4f341d38cf60f1c2f6873304f6074a1e3c8610c860f1a14ec63d053a290445acb411e710a7664285ed1a9e09ee3d388a50d9e1dbc40f905f0df6320c55a87d3047609ec27384bd053a22d231ec53f0c922e8465e87250c7a14fc32489fb069a29046a18a2a869b0d341a389b91b22279a65eca4113f6192465e8a2b103e0d341a389b914ee279a5d0c7331abd18f634384670b8a45dc07f8ba10c7a11248c74d5f8c92357c6b69067087a03fa6b6c81f06820d1c324881d0b5a1ca431e8ee7087a40bc82e84df0f920a5457388a513c9357e6af89f5197a27c26afc6490a7e207c1a3881d0b5a355478f8d529a9f286c51f8c5f14a134fe3c78d5f0ffd34de1488297082923d600990f68f07004c007801111e918de3c18636969b203c5a683269a4345548d14d0982da3cb2680d091135a16ec4d94cf1941a28448808c7099df07a41164c4d989a291a66fc34719853356371895899570a1c13647758eea0b043ea4c9f9126253a64acc8516822952642c7350e66274a63fca010b76281a618c2d90ddd1cb651e872d1481300686e8a0c97f3281c2d78a0297972f744fe4b9f918e11625ccca17180628925cacfa9103d2dd628d8800955b2ab430b4b718e7a01a25b4c2af07212d0639b89d0960727543be89d095b309c44ea4ac7807e3e6a55ccb7514992ab627d84371e592aa652b89e70742283221fc1bf087d132620f8ab90979130e26484c30d312a9e3678a5294f7118421d4a758e66279a532c6e10dc601ea4cbc34313f925262ed894892670374191416b82d63cb2464c73314ad22e637086e300f11e6e6e38a068d671b8453a80128b3b29443bb8a58825f0b9409783b5050e0e5a2cdc4371aed13a6176904e86d7178429f8f1f01ba0dac76285e106d62994029883280130024394411f8a7e192408f8851001236942c0443990b220b2159c171086e07f2125cfef12b103a63e2876a807700f401d807b08721c8436f87ca805b0394016824b0dc21b8c36f80e902da06e438640e981ca0acc39d88d901d10aee115872081d30394159873b04961b8c408802d0576219456d882f105a13a42cd86850b3a03a22cdc68f049e08b47d244e98dc61b847f88d0100762b2a09dc81108ce174421a85a7106604ec7af42bb81ca13d4159c0e504961b7c37186e110260acc1ec836314fa2fe40b786308567039439f80e504961b7c37186e1102600b42748685056600f42cd8ff902de20b415d883289d313a4072824b0dc600b4347824f0a021414116872089d3039439f824b005a19f446488670cf6039436f86e30dc2204413582b3105e20b4588811901d200f21c2caab1e510ace1598b6112121c82159c2b31f461c8403d82af16810ace7e082b3168201ea125c02d01ca092c39d8df110ca0e1433f868702da06e4359881509d22d7c576882f1a420e6447585ad06da0e6c0f4879b0e3e11440628bca8d6700b41c280e504961cec0dc816d00fe321c35987b911d63b8a359c0e504960e1403f802d02da06e464386b3155a1c323cdc8b914411c3603f807905e618c2359c73b003208b4357c4610e3d182e5cf8010870b0394125873b10ca00b45eb81fd070a119c347438597ae0e140088aa8870b1f041648b951a121acc57d424b805a092c0b681b9070a23ac55380e50e7e00b41258687037205b41c288eb109619fc0db860b00f20bcc05c8d210f3602ec1cd84ab025618644208a21145e1c34601460b870a12cc016824b01ca06e4095816d00fe118438f843b09ba3f0c79d8f24870b00b412581b901ca0e1403f80810f960bc4305438581ca1cfc1c24609850a09b21c2c02d0496039403f81b902da18c43048081158d092e01680e5070a1abc2a5854d0a8a092c6808b030d1d1abe072802d070a092c39f8bd703fa2e64347424b81ca1cfc33e824b03fa2b6433e8b6915510e16072873f005a03945eb9127049624cc1c28815132d0e16072905501ca00b45eb824b224e24cc5a08a7b03fa00f45b8843710ce0e1420a86af10590e167e186410c2a0e1440b4bd78a02141438d460b8e7e182a5e8c4a70c29) (ReplayFast.packedGroup 6 0x3a365cb86a5090d385e70b8d2b0b5a378c2d3810f1b62324272ccffd0ec623f425280129c2f16b46f1801719d137de2968bdc9b1f1cf4674cf5f1b1d029e00a8d2b0b5a378c2d38f5f1be6029c26f8ce8814f029c174911c9be70a541034db997ae07f2652cdb91949378e2338d2a987b1b7c26a8f751879369665e831a9a930f741c84d218f861f140094ccb87ba004a5ddd0150e462eec5b04c8390261b843718c831705332638e8c7b0f95329640a82e7202a169a635c54d0a9601e2624c9f30c3627d25ddc1b9177501f642d8b1080f71e9c52a407980f201f403d8012987f19d46354c3d8ea61c6a612c4d514f5304e26f858082c7058c30a4be58f1a148c3fe4b879f860f7420a47c18f821efc0094b518a4a1b12592c4651b392c1636f8cc895971cd44e54aa58e6a272249ec73513a924e63998a1c926b0a14166492da11a40fc30a490186ba390a47ac1e10459239e7d08d90803b07ec001801d060a060466548e5820e2b82471c52d1bc1234e3b68f2e917b219c41b486f90a2196468d456f985a15bc7e447eb86d22bfa3c1c4df0af1089642d82248e530d7c18e46eb8bba1ca2112c3b910a21bac11287098c9200b2375c3b9109e214427082e5002a0f2468d80611bd602a47c843c980b6065c47c42258772213c42884e105ca21bc1458c2d00c234840cb81e311f1082e17283b91f8a3c5a0a0c5c708ce1cfc654803d9b863c6a01dc3c9109d00de1ec893d067d006e2eb8df2802300446a74013801e2c140a08ebc80232a3c6d2400f807600dc5928867105a00ec01b8b2510ce004400780130fd6006c480822306c61bac74a87251886305461e403b806e178c59240378022003c00987eb003600ec61e87a9001e004400987eb007630f400d8727006d00ee39f803a806f1a4c381820b0f063fdc3f580110026003c01e8037101214ac299893911c6177478d82251cb1082e3c18ff701ee19bc008800f0026050445e820b187e30946a485910d9a1c245528935159a385c6f0880f11ca0b3c1ec833e8f071744009800f002232942a28df7007a30fc2d485290f0624e43f581410d1a219c7178ecd1bc6385c0638edd11ca237c2b3892d0c322fc23f5c7410fd62b6c70b47eb8fd623840168df70022004c0078939007a00dc0a590f5164a1a346f1861b18523fdc2e888d291c317745a847eba19e3a5443280110026003c47283d10fd61e0c70a8ff70d46378a3f5c0110026003c49c88e5219e3a54375834305a221943f5873b105e08041b68c3b1bc51fae8678e9507a21bac1a182d111c11e0e2e387828297178c47341418fd6378c0a088f521ea052a470ca9518791fae0a088f5001e004400985ad02961fac3c18ff7007a00dc2db88e716491e0e29e8ca482831f440a585ad0022004c007803d006e05043c188291e3610e401d8e588f071f440a585ad002600440078c4317ca16b43f5814b188630f40a086eb002600440078c3f007a2b447fb87a911c22c942db8de31d1a43fa0a0c7d102961fac0098011001e25543758e5910b605046cc8e171cee1e0a3f5c5ad0022004c0078037187e24e43f58ff70b5e16cc5928de3170e00440078013029624e43f58ff70b660db46f148e78e8237ca3f5c14b11ce23d47cb87ea91cf004c2d6800f002232942a288d30d1a239c00985ad001e00440a58ca50a5230fc6128ec906c6385c74a82d1159632dc61e48e78fa2004c2d6800f0022052c65285451bee20c43f588591b421894609883c8fd7004c2d6800f002232942a28c4882971fac2d680130022003c01b8c3f160a239c0a5853d127216ec2df8b251bc6422c40f414b91ce2054008800f00262c143f585ad006e30fc7fb85b10b7224e46f1881f0682408c0a580dd1c2d356628f8d7a91cf2c1447387eb103d239e0088013001e239c1a085ad0022004c007803d006e30fc1aa8de3029a169c0e78d5898931a3446949218a4a121a3f5c0110026003c3f58c3d0e56239a3f5c7250b5a0044009800f007a00dc61287211892248441687eb0e4a004c0078011007531260078c25002230fc009803d0b5a1c946248eb70e66006a624cc490e3d3af641080130022003c47380130022003c4c5834b1c2e406c49a4eb78022004c007803d006e3564292873d091934ee42f8d3a898b14d42624ea18afe13745e34ced8b96119c2d4489b8332198a21ac65119d910ce2338d8f086a00642198d770e3e21cc15b889a9d2716840db81fc9d172f5c0fe81b70b4d39f6171836918a62c1c114824a9c8305f42074db985c60b9c5d190151b7138fe7c2871e9c773a6c74481071ff51ec609c857c893312643d8874a9c7313dc1634e078a5a241441e8565050206042658bc910f2225470380cb05fe3b0c4074e07813e1bba6fcc5d9115137c63358a3a91731b8c45c8a6500fa3e8a6f4ca25145e187c511424b92b2029c1254de59f5e27fa3f5c7eb0919375e5d289b297d31cec56d4b4197d22d045094dad9b5a27fa6e3ca3b0eee28d25f4cb4117d136e60db85a29b6f186477d44ad85e212b26d3c0f50eff16dc59546b78efe1ada6d2c8510f2630726c4c5d908712d464328b509adb342c51d8a450c3628826a7c84f109a0eec60e4c2f8dba203a596cd4f149e0b8c1b28b2d002a00646178e3f1c56037418f9125184130be37382e30b0a17b44c74bcf8736))) (q (ReplayFast.packedGroup 6 0x2fa47378dc916820d8c1f8836d10961204244836313ae27d47488af913dd12264888bb91c0226da14ec451053912064ee8a13090228920f7c18d16ae0e4c0f7826c82170ff408583c9131e1e2c5bb8857105a1e5c6168b7903262a443ca85d10bd22d047af888d15f62e1c009851b100a140c4078489059e3cac7a48b96931f215c576410b90ae2bb44c74039821600e24c7c3c910ae20bc1a0882d07fa2de40c98797185a2a443c58b9b007e186474184150ba2263c40284751b3a1c84371901c931f2d041e787c107ba244440790ef0d9e43c21e4c857105a0ff43cb8c2d15221e2c01f8b7917d22ddc2e88b4117b645541e481e7131d33d66b289b496572b544e0488d96ee4142302c911196d0ff642b884d109e2c0442b882f07fa45822b6c5d10e7e119c108850508e1103617283b91a4a0e5c0548189041507de0e78869083106160fb818511190e1e42085f5073605441ca418583ee272c6e583d9068226fc1a989a505d6390c4e385b5030a27247f180eb165506160fb89bf06a626946e5834104ea270c17583d9030a040419c418583ee272c6e589bf04ea270c1ec834106a626941758e43138e16d467a8185070e3b1c1c8816702da39842068f0714fa1814165825d00261f04831856d0d66014c71c88009e0f3ea440e4e6187b20bac7838beb0c0a2f665ec89cc8c0b29f419b822904d90e1e0c281f71396372c4df827513860f641a08353134a0bac721839b1f860ecc4ea8605070e20fa202c801080a1ff21c3c3870956396a1c3c76d0a7e183c30a812b0d1e14141c387671cb71ddc4e746059cc227120c2c1f71b9609d44e18cf50c3206144ea8c2b03ee09d44e18dcb13963b1c3028e5b0c8e271462f8fa91f1e321a72dcdcb03ee26fc13a89c307b20bac763816719ea18644e5834106a6269472189c70cde16d403082cb1cb6103a6d4c4e1007e36a20c2c85f030933d60fb89cb137e0d4c4d28dcb06823d6413a89c305d6390c4e385b50c591036675840d20c5223613a89c28a2b0a7c4e641f7937e0d046e5835303ee21844ea886913a23b744e18f59134a0bac0e782cd07360ebc7e183b117ce3f8c19b810119ea05cc446851505d630347cf45158ff2145433e8e598bca1b0267ac39903d20abc11786310dbe2df472c488d99ea273a166c2eb081e0b341428390859b0bac44682cc83ef26940e789bf1e9e3d6420b8413051e3fa47ac8edd03ee270a7acc3d91dba270a7a7c9a5039e3cc47a78f299e5230727a7c9a5039e3cc430c89bf13aa3d3c20983d918f2270a7a7c9d5134a3cc479cc61918553cc62f28f949e530f147b14f1b859240ca781c1cf0bca1b2277dc7a70fa538fe71f871a9df30d2454a443f8d3610fc34c4de39ebe3b9a5d0c8511742213a3efc3cb1bc5132642d83c31a72132468d87930fbd3bd633789dc9dcf00f478d85a30b5202047cc4ed786d234f2766c2e705d201e2746c0d906ba0c72725cf9d0d1d385e071831c9ae703ac7724cb38a0a1a3a5dac86716211f86209841905560b323efc19706d235ca179c2f300f11ef628081b700250d663dd87bd0025070e3c587a30f7a1eec3dc801307c20d640e143b785ca0e5a1acc7b90f162fac3a987bd0f76004c3c683b707c21f7c3b683dd06b21f843d1876d19661cac5da4cb38eda260c4df4bb58d9a2b548d747e1a06227621acc76d107a06ac0dc81b10c32066c85a835901be35b23efc1ab0fca1f841ee841906821f7c1b489cd1cae292a3efca090eda46521dbc1ab03721f843ef876d007e42d41ac83e107362ed41db83e9106e1774619cd6d10810ede51d8a4d13fe1b34619880f05b20b4450883b713d530ce299852d145e26445104bb587363f7441f8a59149a27fc4f5834717ed2aee4088ab58eca13fc3b448ad9022151c2a2886f8eca1dac26a84b48fb715242a38078893f3024824431790223c2418b857d088313742bf404987c601220edc36d15fd02963668441088600942968b6b0f5232cc4078c3303b62f842f987db014a13ac43a88ad11a2127c3b7905f156a2ed455d43c79d4e0f1c4374de39926213a6d4c3931e0e063403040d581aa01e26c7c5790afa11346e28fc3072535960728a1918521864625903895370ecc1c841d199362a6c03c418f831e0742699c2691a6530664348c188daf1b5c7254ca588c2112424242278dc6089c6d4871c94c31b8423685a30d0211c62d38e930b45096e06f86550af9029e2d68d2b1bc634040538d8f0a92151c40a881119d21c9423885a916da1a0c009825b1aca0ae419f918888e316b46958de31a02029c6c788110a8e152403c8ce90e7a3a347af87250a8a20542388e17045207a438a8113010206a45308ca5089e12d4243876b0a1243243e98ebd0b7e233275ec7a7136d385e05384710b5a34ac6f18d011b1e151c2a48ce91ebe1c9440a8e170226406c1ad8519066e121c2278b9722462982746c9b90b7e287270bcd2b022246226c7c54719d220542a4873d14aa363c6528a589b1f151451c8f4d143d32961e1886115c6213c7fa8ac71839029e6808d2b1bc616b42d385a3036e19ec34080a700263fc40898ca51b72382c39e87c512120d6c53e4d019a02461a053cf5f0b5a378c69585a3002e363c0538e171376287c51c85bd14863a3475e8ec587863ada75eca551e9a296275bc86110a9) (q (ReplayFast.packedGroup 6 0xbbc502415b941242b45088a0d0e4e002c42d8d990bba2d94788400b81ca28143028a071402002c0ad89ed14120d8c3398a0d10ca397a339c66b0c3614b439380a50ac918160058b9d13d9056e00589ed17b626ac50085ad0b7a2d9c503400b941203945028bdb140226ac0ad8605001619ca302c325141214b430246738bc6308a005c3690015056e5038a090d9a241c4a385bd0cd6186c2968ca105ba22745f081c10ce6056a5edcbdb1411076e2f481da97b70db487a85e917b532be2f08832974b07ec5d28d70995b073c1b0841698fb16c45014c2386d22f6a219c5d11ebe3a64627873f08ce2d0c2458ee708661ac429e8f5297b72bfc8a24bd78d06041c67646738ce63d0a5ddce0711bd2e96404880d14fd2e2e224857897131b8437190f296ab05cc40b469f8b6e1a7a24fc551093d2cb6766900a809f013c7a9492d902a24b258dc73119a1126636a8498806f0c9401b470d82d21c320e0c5bd038129863ed918e926331ac89b490185c63a32473c54714c11ace29f88e68a97152c359404985d60122301c2e31201150e3018c6a85df24c405541738a820bba06bc2ed02e501e606b807882cb059403c415f82be01e20b4c16900f1043e0878078819f033c03c40d381a601e2068c0d100f105be0b78078815b02b403c42ef8a8601e2054c0a900f105ce1778078816702cc03c4099813201e200bc01702e5005600a8172822700540894115802a045208dc01502352ba64e4862513892b5e23185d30b512abe5358d4b103d2aae7978a228323277c76e8a04830f06440c38d32952b00744dc4a658bce2d9a491c9c9152a28ca48ccbdb1431045e3128c28816302c408b48b99ace35fc03c489ba07220f2428d03914311e064ff8781145d0aae155841882eb05d476d8078857f0afc3ea484398ee2732137c54504dd0bce76e89a685e30bc417947cb839e39623e4c0130f862e02384c5cb16d9082e0cb8c2d0c92035c143820a8dd719ac2fa465d9caa27422d0c3d907662fc4240884e8aaf202441e85570df1120627084130822064c1488060870f036445d42ab88260aac0be410181ba0cca00ec4970bd20db400e8a3701ca14fc1b5838713f61af457f8833214e1c941ec82eb066e321c080820f1ac241da1c3c01d146e125c072836b13ce292429f85e913a2088e16886cd06861cac728401d892e292411189fb070e0b4400e8e2f197228aa00ec85b14ae0e1c08e84971492088c4fd82d11332258c49186cd13a20d0c3958201060a0e9c1d4880f14fe210c00e8480870f0db411189fb092e29244f389d104361b3439590770992295c32e90ad05ca0eb477f85ed070e25fc71985a08cbb0b645ee8e1f0a5a28ac7608a1c8b430eb41db8d4902e50e1e66c831f141a03745ee852d1439088e1b685e9092e088c4f38e2916ce0b8c5208b2d145604244cf8e431e1e0fbc5b74223892e29244e8872b05ee17a41b68aff14ae168451585330cea088c52090af0c3e0f641758b31066e0404075820f20ee19746bf807903d20e1a32eca411456155450e42238bd20db411145a186da2bfc0848b3116ce429a080c01502023c3a1ddc5a107762a3c616884c8b43214432e8d1a8b370d942a6456d84021bea2a6c5e90e7e20da2a4c3650212152440a8b550fb515261b285d51c9a29b42378549037215344098c228a9332bc2a4454d8baa29b42378e4d0372308c55782ed05de2eea2a4d0150b4232b226ac73f08ce04ec5fe87db05d112de29f8fa10af215f4817844d0f9105c64098ad702e10f163e0872086eb453431f909e82d714fc0b58617222e405a174c56d16c509be33d887282d7153400b808102d5089e40982e705d102ae11380ab0c9a190c548861902160dd4072802d1716216c580829103560da489c8a1d148226e44f38af91d3242720d5c419082206ac48c42278156190c11340ab815609bc42c85e71bdd09be055822782160dd4072802d174a32ea055c0ab0a9a0dd40728b8b10b6214463e8f5f16022aac26f84db0256313c574800d0d1d02ae1ba80e50e7e042c1ba80e502e202ac0168b8b1926331440b854b00f2216c4288b0109b6338c1e28ae31b822bb4113826f03e6083c26a8013218209d425b44d581022f5c6f342b390b200320b8c6e10dc601e2055cb8b02160dd407284d502e21e74649829710a2216441480ab02160dd40168cba82e30acc2cd88b902e113462368d76856713fc3e590fb00fe2994159437589a21bac7c3837489a31924625438588fe053208fc709005a002442885e11f7e0e1408f404f8216219c58d85cd0a7a15142a485a9009e06a426886c70a461fec44d8b88997f26f45228af9144122b63ed826511592cd659a8a1a98b314b46234bdb936a28cc51e8e1113c52bee5028a011356319c4ec42e985c60ba480a8e3e82171d040854adf86720cdc6be8015045d263e32b8b00911b28cc2968a1890af272429689c48913100c0e2835921bd120670e8880879339a44fc410b90ae042c758851710a20e6c417882d06820f2475f85e904ea27645008f27197e26aa1fec08100fe1f3a1f8c9c305a626fa1e4c85715bd02e605c807882170ff43c5879715223164616810b16f2063401f88570902263c1e483f116ee2d0440743f1859e24441c983f1105d12061fe878b0f2e2e6c5488c59185a042c30c88571c06) (ReplayFast.packedGroup 6 0x362c39e824d00361f0415d801280370cd47af8bc316ea359441c8d8b0e7a163c850859b0cd216742dc88070056006c21e8b291a6d201e6968da08cd3362c0a5889d208236822cdcd8b0e7a2ff41f2870c8b1f20e46c58be90b3a0cd45e1844f96ea163c6b24335836a035c60d83610671093619a88391b1609341f5859d00d2395c72d43eb90c6166a126cb751aca20e4034824d1b4220e46a1859c866b11445ba8d65107201a45e18335100e2dd46b28da10b6e362c41c8be921424104005844f07d634346e3853f20aa05bc7258f2c889f3bc469b43359ebe2f0c6c5876d1072149419a86690b3a243c2f188630abe004c71681ad206a113a19acd8b1ebe2f0c5ba8d65107201a419a88079a521672334cb751aca20e42c7c0691a510cd629285e310c6157c33441b596ea359441c80691b161cf43b681b508a21194230833517863d7c4798d290b3a2fa4850858f121e178c29288630abe1ef4334ce2d172e1afa2c7c0eb1aca20e46d090430b6e410400588071b8e19a4299858e900f00b429f8f2c866b041430590468663350c6d041b581d62dd46b2883900d2362c39e876d17fa0cd408281a9036a06dc01c8bc31ebe1b8438f8331100e36842db8ee51042371c2ce8955185d201e39e8525005621a4223841316a2201c588828f1f8634426bbccc31a6d0cd66c5873d17fa1db441c87c11b3a1c846bb8813171208ac198833522263354009863121422bcc43488d9216616725bacd8b0e7a119c5fe8dc102222dd26e0c8391b161cf42338bfd0fb601a457085a71a6e172c2e88da11cce16721fcc3f9100136163438685002535863bb8a4699d30da413a4cb3a1ea362a617c0e517d200b4550c275001516663b68d8b0a8e07244348599100e1b243ffc2cb1f0516662928d8a8a8f21a43e08ee90ffd013e233876d1b162a846768d8b185e20445ac87db0c16151c2c288390eda2a84027859d027216640838ce8985f1db46c58aa110e52dd63e084d1021d2a8643486810d061ffe3e0801305921ffa16dc2db185d0fae3378da080d343241a08aa100d2396c6598d610b3a0d2c6d682e307d62f9c3e08b75160e29f419b80130452411c3708b2496eb43241f58aa100d2396c6b0859d069636b465982e317ce1f043b6900115e601a472d8d610b3a0d2c6d68cb307d640048648aa105c62f9c3e0876d07f21cf45ba4d4d933e329e08482290fb63a6a1f5ccb300d2396c6b0859d069636b41718aa1068243243b68d850c06267c6a681e1194e267c3018d4d03c20cf408482e31b820fac18d4dc188462b5a6d0c777147d36160348d651b0a3584783859c9b0b0d045508069196635842ce8e5b069636b417185ad0b6234dc71e80dd07363f746bec44d0b06359e30c88409acb1ddc5144d61954243d48644cb380d22a848648e5b1966428269bc777143501a655090c913aa01a44f58cb386a232ca034c9d5154243240348dad069632ce87a859c80d32a841a090c905c643d42ce8eef00d221a465983ef1c7a400a659ceef0c064212034d0c906822a8487a859d1dde01a419e8afb020a368478d81cf2109306e1ef83e100252bee1719056867b40043014069a1922a8487a859d1dde1db4034833d133e2b5c107850515e641aa19ed0c921ea167469b833c80d3432455090f50b3a3bbc075810900d10cf6864851b068243d42ce82e314a61db45798803149a2f34107833d07d638f43008afa80d328bc864851b068243d42ce82e30eda34dc57987fd100632cc034820f1b8e0cdc33a83eb1c7a306c5104d378a0a2e148424cb3a192294c3b68af320d12a866598dad15422f0c72d83550b3a433c8644aa1996636b44ea89bd06aa16741a789eb219221945504cb3996627541a489bc9967396c1a48bc38eee26da588c8691fba104c20881cd0596018257dc81d0b392bce39e851b0ff9283650681af0029283688981af002d28165e486b704061c024f6cd85066d251e0fd86fc8de72c1469f8af28c0b0b2c69b880685d31bcc740400b80162844302889d2209002e0058b1113da09344d58a0d140218141598a0715f6281405589470dbe150c54982e905c6280c5e189d895f7281c6598a0d00162c444f6824d0bda0d7c57d4cb39a7a002a637c73f18dd22f61b188bc9623002c39f8cb31aca2c42659ca0d140232cc4d58d611406181461489d89acb32cc6b091431406283450088670aaa281a6b0ccb3064a22740058d4b8ba23a6423388671bc532ee3b68cf8913b227450685d1212a18142f489ab0bc6281c500800b0e762b6c769455f8bb2157a0bac6df02e928360058bdb14192c662ec8b18941b32ec4708a0c997728443be8605107932ce24b800a99430d7c1718229194113a617184e9102e1b8403c4ca1866e2b34483c1b5022918163028867120d308e3458078920f002c00686058c0a28042ee8907141a2276005873b11392fe62f08096920f1814500800b120e28445edc85b1c11241e50386051402187c502853f13861f443028a010c32002c2ee89550af20da4789843d13b21cd473a46058aa2241c349861b0c0a44024a3c00b01561b7c1748a030cde1a4c5fc873f0aa245f44a38c6b17fa114421449478dbe05d42308c9b096635dc7688cb285d31cfc2a282e8920f281c020800a82b7119c2a2867b0b45002e0ad88e100152276432882c8c0b)))) (q (q (ReplayFast.packedGroup 6 0x2bbc52b40918122233400d8a9508663a3c00e86a70d1e1c844fd8747005a268c3128c291a9628aa3a3ca95068a0b4406391028e43006c219916706c60244466801b152a10cc74780c7005a268c39085ad11bd1c8634788328867006c54a872113f610cc51580f5012223342d98747005a3b944d14747949e1b3c60044338036007421986a68e431a3c5a185d101221a3c5a185ad20b2233400d86a70f4628ac390871b1022445405d8bed10ce2902390c01b012228ac3478b43119a11447a385e3148102463538091053b0da44aa409180361a3c3538b19024e0f2451583f71d1e255454a85b70f460d041b189fb01ea024414e859487931a3c353801b003a2c5c1b18d4a80371a3c1e4883306da006a1e4c5e900371a3c3d3801b147e2ed439088cd0f4e3af41e48a531d1e031c3a38625146a00b40058d63069e273a3a3c7a70792322452947218d1e1e9c00d8b19147d10fe37086e300f1006e35387a70792294c75e843f119a1d1c74780c7139e0d3c00d8f2f1ac61c8451a443f8e8e3a3c75e86930f4e0f24529891f12be1eb4353868f0f46273c7af834f0f32432439a820112d2376c00583a9074e17740a08c6f145219bc2db843f0c32364c704895507ea177429f9055041212dc3f4822d0e3a204c6c747479d7a1a3c1b488330b5a1a4c3d383c90ba2177451488cd0ee61d1a4c8c4511a1d0f2605589a30f4e1a9c347885b1d662bb4416836d0b5a264446683c91a9628a21e4c52d0cea0f224c8c68f10b62bb441685ad1d660db405589a31b1226446e48a290a660f224d1ca370f4e28d24caca95146e29045158da713f524b62998c46921f277c4d38da713ad1fbe2ec8ec88d1f1cfc35343318bb20cc441944e989d244520bac17503a3074432387ee82eb14fc34786190c92243c0ba9119003a2e9a487ca571afe0b8c55488408d1f14fc76d801d121e35fc3728c9b0966331462b812b125a40ec6fc868e921f14fc0ba911922cd07461758c0d03a1239652e881e83a314fc6438edb03a205bc02486151c36004c7c08ccc80232164008489d9cee291a431c863186a184430a84fd0025218e0b68a9c906f20542bc48278786201e155831a8f9f0d9c6ad409d9dba002a001c0cd000602723d2c02d0a7e205a394c2e30e511c86016800a8d7f28dc54a8c6713cd19a60ca83948c3b18ac440460b94521e9489a44d780c23e0c35f84d70af117364078d7905a227e22cdc2b922d9166689e89a70692275a2c7cf5b0b32166c2c782748b37279c2cc8f5b137e1cd44f482750b3614f440f8e5d198e3eb22cdc9e70efa3d6c4ed8f2f02b6277a2ccc5cb04e9163e4338c4289a317345b3449f80162e7413a444f8df220f421e8db6881718945dd43f98d06355a1f5c35d1c790cc6029914c848b0cc48508839066a16746c58865048a1d0487a8c0911b22f0c6b28dad1cb601a41f2c0f522dd0cc61988839066a16746c583690bba0672198c33110720cd42ce83e506d234dc00d80e51b8e14b43128d8b10ca2ddc87a849f18a10f968508839066a16746c583311b421d0441c83350b3a006c0728dc71a6e362c4328b770a5a1894420880f18ce0b4417f8e9111be16b441b433187ca20e419a833087cb20e419a859d0036362c432876d1ebe1d04292890f0bc6209c3fe8dc30f9d088e168880f0a52088a19ac01b1f5220e4034881e849b18ac689424580363582027c61d1f05006e41c8d8b009e167439d833510ca006c5e1826b049a30ba00dc839003636b4027859d1b161cec56d90a105a201a472d83e5048a34da1f2cd8b1072013c470859c866b20e46e38335178620e4027859d1b16219439d801b1b5a0f942af89911b42369c6b243e59072013c2ce8d8b0e762b6c850801b1b5a0d141688d37018e18942968c3b0dee15aa19ac839009e0cc6659859c849b17845af41b58d0232a2027c1b5009e368412685c10b6a16ec5e18d6511ca34da027c839066a01a441085ad009e16646b285b11a6d093641c83ea836b0cd400d8d8b0eda1f042a381b5049a0f9400983f91aca0cc4850851b15e63e94400840b11ea2b9a1fcc3e50026362c3e08335003611bc5ac87210dc608b21f2cd8b0f821db419a85471b420fe441c83e51b8e0b24400850913450fe66c585c10b6a16ec5e18d651daa34da0dac839003636b416c876d1b160cd42a387c107a206d46b283f91042325c5a685ad01d614a474b43f9907201a21f2c01b0eda362c19a854707ca09340da8d65107236b41e887c108ce1c841078069168906d641c81b487d701a441043e58eda362c19a87c107ca0f6c009851b07f22bca1f2c76d1b160cd42a387c100360fac85083311aca13441f282f107263f0c2908404866320e46d6834706610fae3b68d8b066a151c3e0801b05ca0eb453c839102ce0f941f580831e4a3e921f5c0130d1e0b2412c89951002136403043e58f8213440b786e316b2182a19ac73d1b150aee0b68a78849b1ddc50541fd8c4a300a0a5c6810d06004a00dcd8b0eda1cf45ba8d65003602040a58547107216740dac0690661052e6c5801b0f7e1db44328af2803706d46c5873d00361b8423081fd049a2fa40a5827500160bac1f28e268297052c1f58f5e849b20e45ba8d6500d216741268bc31a86368441c8d8b0e7a2dd46b280690a4a17946528d76849b20e4227859c8037) (q (ReplayFast.packedGroup 6 0x9fe4d082790e7e26741aa834b06a225bc4bd8977051e1df413f428f85c61c9441f883d07360fac4c0862513122c5486c427f8e7a266213cce5704ef1cfc4ce422b82223ff20fbc4490afd07762dc85b1130203744b741d78dbe1c8c7fe833a83471b7c38a82290456034400984af0ec5060e1718f1882bb1b6410a8b7309de11620a2c6df1c9103360e486bb06b242e205ec36703ed02861308396810f01847c18b46804712cc17840038bae39ea000c04b000208040014001837a274c1d0884110f6008c36d800080470bdc0c2400185a605140018023074221044c184cd0de2203c13f888511621a4c18385590c76021c2f8800104ee0a92043c003130609fc1d08841099a008c0a281d70c3901ae88985aa80430bdc035400385a60e8418588410306008404381bd0006156405080bd0346033205ec3a11082260c266814505a6223c44a889910f209e44a2837b07aa17c40ae400385a60e8418588410306260c2668021010e06f40a2880f00060d4c05e89671d8615ea001c2d3130609143a283a100060c2a035c3510309000e1d088410306260c2668021028a0b4c6cb8d7110f2221444f88951162000c152862500d5068e1a9834f13a501ae1b883a11082260c16985590182203c0ae81a306ee2ce403581dc83af0e84420898305a6075c378880e84ef0e8406241d78be238740eb8f00837b3b7402581bd0abe17641d082d30d7a43d41478307017622a44b483a105a60a3c5648ae5028a270449d89cd139233041e886d706ee09dc0eb8e210c521e1c422428f85ee16644e08345134901ae035815c837b06f41e9839f10ca06f41e9839f051e03941d0883906f21b7c814439f907225f463c437985a60e8414780e50bce0f4c1bc81bd074220e41b7898320521db43dc839e8bcf06f414780e5074220e41b789830eda0f4c8148a1d0dbe1ee4432873b073f1bcc3b243798e762a5431089d0837b06f4147c37900820a3a1bcc8391ada31e2147c3a110720a3c48d8a1912b628cc428888d108a1ddc3c38789028a0e841698de11ae21b443788e21054a0e7c7b2428f87420b4c14f86cd101e0a3c50a885704021cac731830a851f14b450e8c7910ca14b45a083a110720b4c17b836f1ada17c42e88379079e23b4574828f010e0d3c4d64145828a26042f3899d1dba29744578ac894bb012c35e897b21ea0d144b745e790f625ca0a2cc790aa218bc312898d131205144ce80e514ba031c4b785e712e625a41a1897b0e7e22f252ec3a105a60c2c457c20112e505164b9862513062064032806300860e841698351028a0c1c1bb8b39018215640ae880f113e22bc0ee49a390c236624b5c2c910d2073c0fb8417007e40124aec05f00b6198a498c7db198d23a622480970afd226e6bf8078912331ac4988c1f0c290b1e14c82c68f9f177c3e7411399522b840db811289db0b8c84b44eb89d613b42f9442d885a17ca3d2d0d31099058e6358199032a058c25980b88f0329f48d083388eeb18fc0b6867f17551c7600c86e7096910967a68a2280533abc014409f853e1df444d402986d200a4392873f01ca04546c08b491ada051c38e8745013e31c454a8a37149216f429686cd18a1027e49589d514ae28ec5268dd90a5a1b3440780a515b22ae436c856b0bea17cc73c81ff084a13ac04f88908e3b00a439f80e5022a051c6b68d810e4a432441e8a5714a628ec52680a51149051e5a4895d0cd637c414f8a32822b0f0c42d84c90fbe2e82073cd810f8e2d242d781c0805301f41b48afd106616b42f4802901ca158c5a080e705c6045462987a5164d039e6e487c7177211e2014c369106617a457e802900fa1fa40a387c30ee62d2c073907b1b9243f43be802d107a002c8d3866f1345039e5a586df06d220cc2d6871d11d2205c09085290e3e1e04228858d0efa039a3b9cc1b1cf91c766b68b411696070405d80e1073621043c041c19ada2d042b38b991442313450a41478fd21b7c1b488330bd216b457e807d0e361c742288121028e23a405d8b411b9235b42c68567142500a603e8a5d092e1fa482480290ee641ea014d0492192006c3b9892b12d6275452b8a2114a628bc8ae8a45137a1cd401481c10eea2cea3b9d0c906d240a441e839b0ee6469c4be80e1181602ec565873517da271252ec0e5219236045a487c71ada16bc41e8a57147619cc52649a3939626cc45bc2d907a222da073c0e71079257e50e8a1b142a341c50b495d946e19ac5204117952a287451b81171455247e60b85af087a1a6479e842891d331ac40b48cd85e2205a3f4c2e312ba3b323d2c121049504561b483e10f4a3dbc08a47a585c60da419d8f0f024207842ee8bdf07de2d6a08ac11516591d1e2a0857d0af2036c3c888e88e431b7c8ba46a781a615f20d8c1b100290c5e17286e7062e01e4190468f85d61e92147c26b06da073c20b8413206e0a3c0308199032a1b242418eaa896b1d943b484ff0969002600480e481e72e4469340ef81e603bc53944f186ca32ba219c07906390f261b68cae8277204c37186e100f23352093c36d09e1024640887db0e361c742378d868037006c54a809114ae02ac4d1843313f6049c09d8c3f145504ee1e486a70d1e1e8c09d8b62824f006c0488a57152a0074353868f0b5a10e409385bd0b6e23345158f5f028110ce347801b0122) (ReplayFast.packedGroup 6 0x11c54189cf00ea274405e8b8f139627540348b2e808f215c4e489c5008e237c2b389cb13aa18647624047938a272442b8bf4806b0f0c4ea8fdd073603144e7881d0e4a1ccc7d489d10f7214843c6840480672e2466a403186ce177c06e907117060e6c7ee8d7d13a900be0178967061600c413f894280630c2c017896706ee09dc1718033008e00c401a8ec102020fac4a782930d66254c299859284ef0c2c017827712cd011e185802f12ce011c13bc277127d011e0178967063e253c2dc89370b6a255c2d6830b0066037449d834b12860b8c023431f861600cc0178967063e24fc7608377926e0d5449d430b861624ea1a9cce70d8d0c7e017827712cd0c2e0178e5712cd00ce49d802f12ce1cdc019427988ce172c246426b97ce090e3e08fec8067252c0178967193e00bc4b3824312b600cc1a5835506a2250c49b8d4d127d00ce13c802f8486256c39f830b129e00bc0188033176a178c58c826b127624fc45e894b126e44f406385b3025900ce4ab824312b600cc49f836912aa0c7c4a540338616253c4ab866f006a00cc22d894a863f0c2c4a7866f006a116a019c30b129e090c4ad873f006617741e48c6f126e33ec4a1430b8486256c74c85d1061621944b1430b8fa2090c4ad828f8e7e125c6378d4a84ff0d2c49d4279903e259a13bc3511275090e019803516e61cac49d400981ca176442c8008847f27bc2d889f084733bd44f0416184d209840b48161095201820ebc78b0216217c0ee89e9109e042c4e9820103ae042c42f8d990766283c169839b047228b418289971602148408583b3141e0b4c1cd885f1b32287c3c58621061626ec05d85d3091222aa11cc10b219a283a0eec3c3109d075e42f810b0d9a1b3c5258a510e7a075a0a7ca37021628e2021c04312e5023e1d98d3a811b0e6c57a408b8ca230da03ecda9109d019e0b2806080cb140460d406381ae112441b404381162674047808d06a20d2c1aa897712f625bc0a78985008616b42d885b503ba26044c68047870e0faa022cf291cf5010e045899d00c6019402280670086011c03e87790e6220720a7c08b133a018c032804500ce010c023807d0ef21cc440e808b133a023c1aa896f069625ec1a88977029e0a3c2e7898c84130bac7db41a385c60f0c84b408f8116395c4ce408b8116268403e806300ca01140338043008e1de40858bc11331022e045899900c6019402280670086011c03e829f0ef1022e045897700c6019402280670086011c03e87790e8243d47e788d912de44f44c283e512f5022e045808f0e822ed487a8fcf131a25bc4c2866f0d3d01f603e831e81132194701407d80fa0d4c4ce827901121cf43f4407d811201f44bb82e312f6068c1a4896e83470224046899d0682085a03ec089011a267403e885b06ee268203ec089011a26741a0804500ce011c032804300c601f4445882f1c06266400d876f06f102361a8834b12ee0b8c4bd40898112267439b8277011a2684044899d0e6e207c1a5835512f625bc45d814f10390236022804700c6019403380430112267439b81a303ea01f479b888a8113068c0fa80890ab61cd44cc84f5021626344d08865181238244c2827f130102260228067008e0194021806300fa222c046808f01121c9439d899900361dbc3eb408981121cd411c8999047e2fa44bb40898682068c0fa808d0112090c107837b0dc61b841048959165a0344566896f069225ea1bdc34118f6255410b896f069e0d244bb877312f5068e0d1831f92ee0c7c72a899c86f3023404787250fad0c7e1bc831f13410de603e804500ce011c032804300c6222c3bb837b06f2219474c437980fa0234047837886f701f40228067008e0194021806311161ddc1bd898d130a09fc4c0808d011e23841bc437b808a019c02380650086018c03e888b0eee023404784f506f3266400d87d886ef0d041a1834f12f625bc2a4898506ee29944c6437784fe25544c0427f8b5e09fa18fc07d02160c7c4cc41a3834626741a9c07d063e2fa44cc431f808a019c02380650086018c44587d100360234047876f0fb1068e05f8e5706820d2c1aa897b12de0c7c0a7c28f131a07747b9898480fb068c03e8353029e26741bb881d0b5a26743f4837906f626140ee85b912de0d9c71e83879fba19446af437b8dbe239c233853d195245946dc43798b5a267436f8981014e16c44c2846716c62f5c6dc8ffd0b510dde4c6881d051f16ec2e085b513020a3c4b7414f86d22ed441985ad131a053c33785d113090d4e39b899d00fa2fa439a899884ff18bc260407d80fa2684046808f04fe26643be87350fb90c1e48e8a0c84ff25dc0d1823f041e2c1211fc201011a022411f8351069e267487a896e84ef391c4bb407d834609dc4ce8eb31582009c177807d06da26044c6898912ee319c4b7427784ee266439a827f103e0d541a5835112de25ec4bb83870786346a13fc6df10c209fc1a0835506960d444b7897b12ee0e1c17188bb07861e447bb881701ba0c6c2a1897f0cbe0a96269876884ff09dc13ccc77133109de0d1885f03af1b7c3dc878b0ec61ff42678b011a75068e13b827f04f20d0436f835506960d444b7897b12ee0f0c45d8eff05c60c6c3c88be712fe068c0eb87131f1909fe13c827f04ee26341aa835112de25dc47885bb0b6a2604147cec11309))) (q (ReplayFast.packedGroup 6 0x3b34732845f0b4e041c3468d9b22a6137c20782910f390c4e1b3830b108e07cc01a83c3006220645c1831b052a2ecc8da8bbd09be136c1898b9508ce0cd43914379806a3b041e1803106ce206442981c717060c6c06c865f00be136426e84d306260de401888e486f30f0c1b38c8308ce2ef44bf87230ed20cd612883199212103a189c5d30106118c47a8485090e04cc56b8505040e1d0c0f38722838f071c40f430b87861f84185803a854f0a9c49a42b1a21e28aa0f9c3c31dfe3dda01ac035006207cc15842bd90be3bfc5d042b19032299a0f9c03106ce177c06e827f047e2e0c1cd81f31fb90aa62ef823e83e711342c186190237207c4208eee806b00c42f2803506f2147c0f9886905521f2c15e827f02350aa60f98869006a0de40188651057907ce01a83790a3e00c47818651057a0d9c19a803506f2147c1bd82b105523c0c26984e10bca073c81a86c700be0e1420284850c7a1ef4348814903e61ee479f8d9500323dfa0f9c31306323b841fe84610e2e1c640f980d0870b00c4648437b86ce0aa401a83790a3e073c2f286c71e06138401883ad08260f74009850519221ff201ac86100690de62f28fdd047e0cd40e7803106ce0af42928e7b056225741728bb2866b0de4608833486f30d9c33e867f00260aa419acf7100620af67e58cc31272207a156c3db1e2a0a9c20742a98bca073c292896b1cf501160188045103d08fe13f9070808b1cdc4e0403587860d9c0e78334806300d411f907100620d2c022827793ea373c4f7423f80620d2c02289f507360f0c1df89ff047e1acc57a89f2847f00c41a583c313fe01141cd8de51081011601a81cf0bca0aa40229071086a3f72022c031069627bc11f886913f61ce401a85e5008a27fc13b82bd055a27ca15ec031069608fc43480350bca01140ad8478855b3d344fd42a980620d2c11f886913f61ce401a85e5008a27fc08d89ef04ee19ec7a689f284ef27bc44989f0847f010c0178031069600d42f2804513fe0d9c0e78903023a09dc08d89ef055227ec73d8047047e3ce420c82cb0ff2102c4f9411b839e3b0406e90710f9e0efc0db88c91fd6046c05942a980621f4413b834b06ce00d42f2804513fe073c154839b1fba147c6b386c885530c2c15587e1082635040dc8e9509ee19f44ae86c884ef00d42f281cf06ce1b1c5c2851f1fba201a01ac031069607dc4f78035150e010c017827700620d2c0fb89ef1d9a240c1b3811d039e1794154852510d22e1473d896b1f7a011c4f9823f08150aa62f281cf05ca09dc018834b006a3b3440a881306ce27ec1bc837b0fd21df415487a3055a336c1c282bd081e454c2cd83e7107a05340dc861909061b021c2c7d513f50ab63d189fb0efa3bcc15c82ad13f2103c36783851fb90aa64fd877d1d9a1184173881510260d9c391822d055e40741548765081e27e47ee86cf0f4e0e163a58447092229ea1bdc83908f10de641c8379077e0dea1bcc83906f20dee23c8ecd102a204c3d0844718490de61b381cf0bca20e476682e705ca20544098291081e454c80e8379085e11e439187e90b360e121bcc83908f2118453d87230ea61e6213bc031069607dc4f7836713fe0f0c13b89f5039e218419ad02d066907de76688150bbe07da13bc0310696317c01ac7250e621fa44fb4031938200c417289c3006a272c13b85df0ba627144e388c11e8e2f7462f87250e0a1fa44e64277806200d44e5827f138a317c0e3c7250fd23ea201acecd05ca20541b381cf0bca09fc4e2803507363f741e083c3062627540a48f0b120a27243208bd0806b179413f8035039e0b941b381c7056209dc4308335909e0c2e20c82910fc10ac62f281cf10d239ec7b38413008e454c0dc869084ff3b3440a81f781ba07da13bc9c9138a27543128276838f3b347b88ef704fe27544e88819190a27142f2829f139a056c44989c6806b3b3440c85090a3e14947ee89d11dfe321403080351dee2c0c3e98efb0f4611ec4e740358a3e3bfc0308fdd0a4a14640e78367006a106420982ab058a0a441918013109e03740dc895d038d00d629289d1103232142f288150d721ac46c88e65233d00c601889c5006a16b42d885bb138e272c0e7804513aa0c2c73d89d1066a00d42d68031138a16c44e385bb1396073c1858e7b008a206c15886c10a1214644e889d516060a7c3e989cd0f4e273c5eb887319da3ff4456427784ee2752158c9c9006a16b401889c50b76272c02289d5179e00c401a85ad138a16ec4e5804513aa073c1858e7b13a216c44e389c910ae2ba433386830d02004c158881b06ce103c15e82ad054e0de43b889ce86f3234c3b38377892217ca158c2b90562323c41e85f3139e1db42488766866b056c28a430b806a16b401889c50b76272c02289d506ce16c44e380470c3209de581883c808f14947b3896b029501160e7836710c201144134035806a09dc18589d5103a0d9c18d82051dfe01845c180bb00621ccc4e88795171e011a185c27700620c2a18fc6e308ce2dbc38f430b97b21b8c4e289c1023a0c2c18f8c71107a274419a8e490842230461889c2863f271430c862f1396073c2f28e7b0c590c2e021802f138a23ec20589c884ef00d41b38277063909fe2f280bd0a4a3d9c1648fbc84ef034405d8035006227141b3831b03ea25fc1038df3051a) (q (ReplayFast.packedGroup 6 0xa1423980810a7e185c57883af02c6006403f863105d6204c0dd840f026a05ac2e280b0826b04f409a857e825711cc1ee82bb02c600640b6853f035a07ac0958891094e16042bc84db1f863cd402d8285012e050c20741eb82c600642398f9d035a0f740b6807f0c62204c15d87750a7e19247d0864b0c8e17fc1d78f3505160a145c3840f07fa07ac11143fd8ae220ac21d886b14f611dc23a83fd1001088e0d6840f00fe088c277886b0e7a1aba277d05310ca3322111c3410a7e088c1b688e884472ddc5ca89fd149627a411189d288e70f740b1816d0a7e12cc0958d831f42098479a416382da058c1788ea307ba0a8a0b1c4ef05e214fc0dc81b708e6058c09544ef8a7e0bc40408d09037205b41cc870d03e2205a03dc07b14a103160628a5882c705b41c982a3095623ac0b1806089b7006403f853f1f4209b409580a3094e3f0a267c33b041e333a260cc6b02de1852245cdcb13a644344fe44898a7e218a242c25f00c1120e5228da7137911ee4bf876488e3369c4d3445b82161b3452444598d9a2862229c6cd144d102e5e2802880870c64156402f805e010c20540ef805e010c077443580862812217c0430d6d108601780431ce5101e021802f0e591016017886c819300bc02180c880b3010c01780588757010c1d543e7808624a21f2c02f008638821eac02f1d850f060178043193901be021806e873f010c7d34387805e38721c2c02f1d090dee0178b3a800f00bc0034379805e21da19ac02f10e10c7e0178874863300bc5424313805e010c53842e7808621e2163c04311090136021804c858b010c44042bd808621fa156c04317910a967758349052b273414f89d0850f18640e342638b5e19ca128c3ad1a91074e0f381e3054a1c7209bc13713a5071e122883c82b73104269871c826f29448b18a4a82670cec483833682631ab4507411b941e292c3d789fc806b1dac27e886e8067297c52a8a4b13a627f43d48c14806300d402285d304c6119c5eb83670062046c7ee851f0066101c26e8c91090900ce23386810266169c0988813006504c66488470823700d4022826308ce2f5c018811b026604c464887e88263098c01a85d308ce169c1b38130826720446488db882630c745c488168237119c5eb85d302b60d9c02381cf1cca168c6768fab0fb60c6c77f8205002a25fc5de83970e460cd41288ffd0631011e0e785d3008e39ea022c131006200d476081d3008a0e6c6b6811a826300d41b381c70262117c14a413186ce071c1918131026e00d42e985a702660a1c14acecd06350a1e2238487099e36920e3c13700be081c09883671ae904c602281d3006a00c41b388150fb60c6c0e3828706f204c2143c1e110320a1c5ca8467202221ac15542878ba6041c1bd41c78fb607844088819050e071c0dc8413081e21ac3f68e8917290a1e40881c5038f1a348268b94826f00d41b38137102a1f6c18d8205176504de02280350ba60e141628295038e071434681371b85071e16280350ba6169c14a82c5006a01141c28ec10ba60d9c083868d1b8613dc09984850646024c1b38323008a00c402d828d050e283420781c7072e454a14ac2c5057a00d2049c093040d04fe50685a6808b00d42e988190a8a0b140228b71052a168a022c0350ba6074c09f83131fba0b141c38545008a00c41b382e7073e0b1c00982ad059e39942d3829501d60b24229840e855b0d9c09f83131fba00d42e981d3058a0e1c173839f058e004c15685451d8200c418f829504f62e521d0cfe100c10c7e1c38fdd0a8a0d9c18e8bb32152439a163c5d31d821a1473282c717650b9e01a83131fba00c41b382e7063e2e521c3c1070d0e16a2189c13f03a6206401a85d300620d9c02f831310d60a543f083ad06f20e1a1cfc0d1020605221c3c05d0a8a16a47f38f0b21d50c4e01a854510322dc4131827b8ba638ec23389410b4e1b8c081413f83a6206401a827b027e0b1601a846704c700c45ca413f96e2098c2a285d3027e14842468137826e169a09fc1cb0a8a174c76083671fba1994030813f064608142d381371e16040c6d7848a827f15142e9813f09162ebc84641318ba639942d481310639098e0e285450626098c6c282c484c70b941d6836707b630d478a825904ce098c7c9831d02de148409f8c2720550c4e17283ad08be118c00983db186a3c54131816e84f700d414a827b058b151415ec5d30b450a5601a8d8503a620644358ec1008a00c41b3827b052a0eb41728ea8852b15142e985a719e203ac64b427b806a3b040188467103e09ec41041d3806a174c018836710320af42a2829503a604c474d8b9483a72e3c2a283c310720c8c5c18d751d9a39944bf8df31506074a14acb8f107200d42e9836710320a545c18e6503a60b1432781f2852b2e3c01a85450786174c1b3881901b20b14732831b0626214c0f9860f052a2c7a189c3c306ce174c732831b0a8a2a441028ce501a10b165c783c310720d9c0e98d8503e61e441568a910bfe0b1489d840e857b0f0c01a8ec1057a00c40e38313078600d42e9836710322e0c18d813f02620e1c041846315ae23d46e185050e86320c391438786260d9c5c18131038a00d42e980310d1a0dee2d4837988ce2e52189c31306f10cd604191531c810c4e1b3830b006a0f0c2e9884703e60c4c409881505ca) (ReplayFast.packedGroup 6 0x3d1a0f6c20f06da04ac01489eb13aa45742a68a4d0d9a086c4ff82091bc2002a0b4c169072505e6313856702f217d2095c8e1025505065268dd9182904ae0f6812b068e3d7c0a08ca9189e1cfc35541ed825601044ea907b145e04ac1a389bd103207b43d1807b0dbe085429f821913fe0d2407a8c97142202c446684b312da1dac133854a84331a3c23b8aa0842b04ac7078a2f01920d1c24141ed868e26f452285b703da27fc07a82151dca032210ac347137a07b44ff80f50692295c39a8a450b6e04ac2a8892b0a7e3bac2ca85911cf2284459e88090a6e14d41098319066622fc79184450df907b6706812b94ae0d1c4de892b149a37643668727025603244ea81ed145e2dac10c821b042a27fc3f880f70d7a03bc3bf8a4483db275452b8a4d0e4e37640f686bd182a27fa0f6c5dd068e3d7c4ea812b14ae293439386cd1bb2388c5ae8b6b08a227fc1078ad119462d941b182090222429c34682e309ee30846ae8d7b0e5242ac087412b94ae29343938dd913aa04ac88d8c1513fe07447b6413583da2da4117412b93aa295c52687270d9a3764095825f16ba27fa095c33114ae2934393834714a644bc3cc85dd0a7e0d7c5a1913300a633cc09a85790afe0c447858fa10c8e42ac6d583bf2132150c095828d07be103a198c3cb0f320cc4839835f1ed90f2e8a68449087a37e429f8c2321010d36280833b03722d821a3c34709e21cfc1a386bd0bc2442c27887251c560d945268dd9069a429c17180dd1c7a25646108bad099d0d3652685e12216295c1b2849504110d1e1a383c90e8241ca1a3c73f079109be13780e4855f0abc677430f83c208ba11ccb37082502be05788e1061e02d605a80af9b9202bc016800b04722fa413a42399b9200b40058029000208e205ac0b51b92199c29f83470dbe205c47083f70efa0d347668a8119350d3605a8aa0868f002c6e4866720ea0c4414f83f715b609d205acdc90cce00b44b8853f04c202d483a829f11c20fda05ac6df119a12cc23a80e901690c3e1fb829f20ea372487c9061061e002c016853f066639dc11c433386d204ec7d9430f87ee0a7c83a8275053a00a212fd13f01c9082e39f8b8082070d9c49940238786366417280230206417461682611f6a10341fa820b1705040e1728d990f2236d406f83f51a4a25fc78b40238a7e19247bb81671bfa008c24440d39b3214f42e4847313460ccc82e83b3185a196c324825f04c20c3c17880d302060e441fd814987ea0522187c5c90a7a112422f86e507960c3c83780a3069a121a199c347066627645608a0f103e0d444e143cb88d2335a1a3c9a304e90cce5608c9484ff08048bd425f8cb630b4324825f0e39011640c80451aa6374c6de41d3902215f2022c3470b6a272c40c8a5b1aaa03742d6827f068e16d40228dbb07d60ccc1e58959073614fc24685830c3200fc27781d322963684422448d868e16d440c8a5b1aaa01141e5853f0b5a1cdc2a0881101ba0ccc4bf81f504fe0fac21e844d1b46452c380876d096a3682022c819008a35521a3c8191aaa164c1a380451aa50d1e4f883471f7506be232851b091905360d381af0299164e40c8a5b027235541e581911aa50f2e2d68f1f1b7609fc06e8e3d066625642bf8199040a113403041919caa271a003c007118904564278c93174103260648a31022a1f440648a3103221fbc2c94191879606422c9c7d1079606443e88028857f1eb415f455f84020b441a18304879703245188bc507950c1e1b18b3107b20c1c76343cb819228c41e58a3b146e219c14f800d146504565e28a368193045451b80c911c2285208ac7d10abe06442af89df022a28ec14f8a33154a032450a89c90bba38244aa873f18de0fd4200857b20f228d22bdc6df19d638fc0b984611199157e08a8a3b053e28cc064829d142915563d58312822b032450a881910b60f2c005811515ba2d6a08ac69304e9032606485550216154434981148aab032408581910797206442d83ca819315443498a3b1ada157c2aa8a230d26372406489f31bbe43d44d8455594763f3c51b829f0aa915c63958a7e8aab28cc0a7c5d1051d0326064814f06c63f3c51d8a370ba20a7c419873f1465053e06485d12291032651189130aaa28cc064806f147503265198819029e1ea44e4872b122603244ef82e306be264c26740c98f5203222aac3630e7e1544417855501d615be4328b31093f00a424f45558aaa288a2afcc71146d02de21b8469016d0f2e51c822513be212c1e783d913e60b4451c81db13620d143518a231d32248a18eccbd05e10bd617282f4832f065c1e5831c8ab72c0475b45599d1232a4570873d0f7e3a4a176c85b1c2904ce17681328a93035c0878f0e8a8701e441a8f6e8a4325fc3b540a381461a32277c56f02e513a617183ea89b701e42be44a78dbe11d223bc4e9194205ca23ac7c30ed511ce42390a50f210ff61e18ede8577350460242858dc229ea0d5cb7910aa30b416581aa844707ac39a896483d727443958a48835b06dc5d1416b8bbe160a0b1c6e70ed1050e0b7889080f7006c03d413d9e1230d209ac3d9075a13b44bf8f14825714fc6c28aad1f7102c60b1801902da01fc1ee82bb08e618c409582eb1756186432480b1038a05ac2d685dd0916071c4108a5881630f7415d816d02562eac3238f351d46))))) (q (q (q (ReplayFast.packedGroup 6 0x14401784cf143627145e284d19cee2872267c0511ada071a252c54f1db5127e6918ba08933346403044958dca1d5c0b2839689270144073c85b01cd03c60788390891b15e45fc858089131ba45aa44838016283a23ccc2d06610486171833b02423c3a23bc2bd1e6511ce37389748873050424e442585ae0c7a207c3ad05ca23e2035c6e70dca1d8427e84fb00d60eda206c3c31a75102667588eb0366062c00a44019f060cc60b98b8b06610c1e0b98b8b060d0fee1b082eb0f010fde3ad882087d71f8c3f288690f2a2de45808659039a105436281b9857206e42828012876321a41d88b010cae148c3ca86c50806200a1d8c86902c20ec45bc87f51a090ec629188691ec2156c3fd8bfa82c321a40a9885518322de2033c26704c2058400984a50b3e019a1abc3db19950d463c382bc8697038c763430399522b841ab86831f11063e1ad82e31836103c0c781a915f503264e483030192395c51c4303819228e41818351076228544e48355069626c44f980dd02020b8c0c18293177a3f747c18c210a3e3c0a1e5c1cf0bb6022c7ee82a887630c0c1a883b1019228e42d885bf14460de44d843b1819228e405f89c886a30c0c0648a39146227241aa834b13e61cdc1a889c9019228e439b89b101ba04048ac81e1133e0e7e022881c86a3317c50a4303819228e44ef83511391088637d8303107d01de03b822086f33dcc018418183020eaa1a3c40308120c8a199c4670fb616aa198c1730af215f422680d500c10c1e0b984da82573b3445c40fd81fa177418389ff021627ec07e89c115821fac09589f8860f03f418389f71072238473540fd93de03f44d4802f014a27d42de89ff021627ec18380e513e619cc4fb4307860e27bc01789ff10b63a6418389ef005e27fc1988ed713ad0cc64f8830713de00bc05280fd135227fc1778c4918510c1e18389fb13821cfc4aa8e0906d210041fa885b13ae27fc04e857b0e6a41e44fc4307821627fc01788e113dd03f624b80fd060e219419888290bc22bfc23c4331879203f2183ce1501fb0db458589ef005e03f2147cdb1104109be1718a9284bf1b7c7d942199146287a106c5cb041908560e7835d075a0f64209886905990836233873d17fa239c3ed810f0b4d07b624986230be506f61ad85230a3a306c58841798a4a39ec0a9cf211839051e1258afa82830c7c46841178dc61b840688cd4813f219c576402f805e2f1441c8551005e00a404f8867013a050204fc02f0aa220e4016809f178a00a44338117028300347ad4117819215447a68116813f00bc7cb809e823f0d8c1ec830706720cdc1d88a0d11d60124117409f805e010401784d110721544017811f1eb600b423c809f003a26e45c989d0823f3e5c01440cb82a6032c1bc889481e306c41cb402f81e2433c01740f182821544072811f01e220e404f86be82831cfc0178551028e0d8c41985ad15da05042b780c901d63b942128a2a828f1544014802f029e051c6e68aa0828f03c441c855101ca03247ad8c670ac500be2a8814701ca07b407881bd0e82032456d90f504ea4124335852d0c5e05e45698567107a241462a839f018e00ba0f6c0f1028e3f3c0dec55101ca032441c80291eb606f47a6801c837b20e4296862f15f2158a0a3c1470ba23f3c14741478aa203c40de8029154200b406481470383313400e41bd8e7e03c42a8862f17d209d4005802d037a1144232846103821db412288fd160a1ee411686df03d221ba0e0cf47155506f66cf81c6828f15446268b4a823f154401440f181e220e45a4811f019203c47a68a40823f03c40a780f10aa200b4520877d144a02bc0a089f512a2375c3cd40f19f9e03c42a880e51a161d0487a8adb22b503c651280f121ea412a078c0f101921d0487a8adb1546237a078c551005a2fa400581bd13c1039e08f83b3060d029602888590bc620c41b685e300a24524004c5e30566042c3f58027014a00241e7884b00160f4473f8b2b13ad002608582b30bc610e43f58027014a1c9483e810b0566178c42c883106821fac01380a50012273c4fc8b2113c9002608582b30bc6002421c885910620d043f58027014a006c5bb87250192039c47d89c1137e2694168876f101e333c29c853b043e087419a80f109320c4a073c5e30fd6039c095ce7713ad039e08582b30bc61fac013908f014b2734524889d13c50146052812b00a21d0451090f510ca26f474c8a2f09ea41ec4a888d913fd01460528bc502562884073820d145e03945228df11ada02943a0805081cf04ac0728a21019214b452686cd101e051c09580e51ada2884064852d01cd051e2e880a518c627aa073c0a50e8204ac65f82d1161a27fa052c12b1442295c07385d103820a3c52680e5028e1c9c0648d6d13aa00a479180a504e107060958a2101ce09bc064852d005227ac0e089ff05a238144338e9883831344073c12b01ce00b4014911a828300b424f40518256288448f869b0bd201444de40e7945e295c0958a2113aa00a449e89eb03da26f42d980c70382039c10a85e302822d944ff41c1825600a44f58a2103da26f40638a570e7e28bc0958a210b66032477281c101ea178c45e89fe842b219c0e041ed83da295c24b8b6b149907b60958029019228bc52b8a21041e07b44338a45041a19cc7a28a4d14a61cfc36f871f08a2) (q (ReplayFast.packedGroup 6 0x1414281804881471d5401a802d0f9a028c05640b9806a02d43c8885b0f4a06345478755072a0ae41e782cf03261e4c05c87c306ad02e60168b41044a042c00780fd0f9a1f841b684e5101e0d042298bf315ca0f0467a40b58f22010c54780a905e2212c1c48357095e1daa059c2af203a0e52056c815042102a64098494812f14b465b40498b4616ac2ea8ba28087351c54787911a6606346254035806a010c294853f019205cc67588eb0316054402480a90f22067c04b8c408153012401a804302e623ac29f8ceb02a20e6c0648529015201445be8c41016a025e24885fa809300d4021817311d614fc675818b002a069c05684090bb2219c3614043809200d476c8043012e0bc4466816502de1d741c880b301720ebc7c140b98c320e6c05c865b026902e67df866081673b6402180970172233204bc043006a35fc372838f023e1da4218809716ae354204bc0431afe0e3c372811f0ed210c42488ed901660b940a88097091a032405486191b9217da04bc0431afe0e3c372811f0ed210c417285d90afe2edc04b411f806a010c6bf838f023e2d5c3c8876d1502014208fcd7f05ca010c22485810af206245fc4043809200d40dc8d7f05ca010c3aa8395007e047c2258f34823f16042bc819517f1010e01a8049037235fc09f8043023e112c0d4806080873b6401a8049037202cc064813f1afe0b94167841b0152003c04b85e1176e05dc02880b502b6061c130875f00c212e4225831d0af2186422880fd0a66014440c883d1082203c14085970bea1b4c58480f902f6010a0c3c6e5072a1da456184310af102ce0598a8282b700d42f0815b02ef0eec3a38849185a09841ca415b819202a4512804900a20f2470a87e7038104fe2ee80350092056c0dc40a9809200d429e8ed9015204fc0b281b8827f14f42e3815a8153061c29e8ed9009200d409f806103a202a40bb81b985e231844664177827e01846bf844b095205da054c0a91afe1b94254870e8353204c178843121c104fe01a853d0b8e061c1d7826107220e5440982f121c22a0c21b813e830f14f476c80490ea21d4c5aa88cd089205de22f831c82b711246b4411989c21e0a024c04902320e0c17882e5102600d428880b304c205cc0ad85dd1582061c225896d14de05dc03088650afa064c41687f320a5061e2bc8d6b09c2134c3b141779582112c4b68a6f00c2219412987f31059056e56085d91f062c644338bb70af215f404b896d14de1fcc1294119806a144402482610232177419841359082014208cc03500920984616805102323ce41c94119809200d428881731afe09840b280a900c2046426e811f8bba15fa08cc0350a222d546bf80b9815205da059c26704c202c44b88fa1002613f470d84c1071e3032024c0350a22012405988131e0a0bc2059cd7f02de0e62024c0350a2201240598d7f01520e62059c0b3009200d4288817310260b94178876b086215e42f080971b8a19a2059c049006a2d5c05c806101660a5c3c88391072a19841728bb71b8902ce7e18b4e8093012405980b989c2134c3b340b3806a01245ab851102e62b047e1866107222d3c2ec82f117d625b42bf4049806a14440b98282806b01241c5803516aa1b7c3658d7f02de03240b98165222602a41c0800f01fa2b041ab80e1026a171c5e381d116da198201ac049071635fc1c68ed90dce14fc0d8805d096a2b0401a81c3046900d676c853d0a7e01240d8838b06ae06340c380c90a521b9c6bf838d02a22adc01a849109e602cc6e485fa8093012476c826901722aec1ab40d599f22d2205cc0491a662a3c3b6839b107e0142056c269007e056a024c173015a0124064800f01fa2b041ee80d5119a02e436586df07de0fa47658831162604642ec868903510356560805106ae01240648d7f0dca12bc1c4876b0ed211d40dc87bb09f21db467c8b490bb2219c7ff40b9801e03f40248ac107ba0d5c0b980ad079e0bc446683970d961b7c13087570ec2035405c80eb023e018410b88e11eb6158c16883450651085e1b685e1176e32bc0e58d6f1ad5047e0b981d102321784220811e83a3171c75040d5819203548798061035213dc28081d11f0615cc530868883a3138c2ba8a610d12219c86a41a9957a04d64708f5b125a1f1a056c2e51afe0eb40708d33015a308a059c5d90d81012629f8ed90a7e0d5c69884b10c8e3e8430b8fc304c206e41cb881321c9003e02480b303a202cc0558051026a01241af83650bba12dc02d800f13360bac29f8817050e074a007c13506be0d9402485dd016614fc25b805b11d23f1c175881701621ba40b7873f05460f8c197800f0172386c2bb848e826b02cc17580490a7e205c2ee8955096e017c1ec82091f8604d20bbc5dd03a5047e0b985e10d4d007e33585330be617d4772801f0d361a640bb8ded0976226415640b389260124470811f016620e40648b490c3e0d8c59883d900920bac0e38d7f10820e6c67591131d8d047e706804881cf0bac54940b38d7a0122044c051005e3602024c02d099e039c028802f05d6012408f88651b0101261b1821701ce01441b18b3104120f6401684cf09b6129417588f31d8e01241cc839b045e2a4c04480b3054e3dbc0d4841710ce30ca26dc0e700a200bc26a8fcf1b01133e01680e7099e014401784db0816276a26dc02d01ce) (ReplayFast.packedGroup 6 0x1df42138809080a11140ea86fe806b003400582b31dae09d2004c0fd003a0394064809b0112216c0ed8009006a014c229845b16ee132469c8bf30c3244a461482631369014e0728b4100a500d60728b41001a00d4005409b803a03945a0800d0016042c028802f006b11645ee401d801a002c2e8801d18c62f1413a401d803a00d42e8800d001602240ed87eb001209d200ec5d106c6452426a819d0111003e00788e10bba00740a7809d0fde0da47608b171ebe1c9405180a50156314c593809b041e044485f8fb920ee05d405440ab85c63b047af85dd16b6306c1f78dfb08c613dc0708ad11af635748bf409b8bba1fac04d40a98d1a020c27b830f1af64262052c8e1029e29242ee809d0fd601443f7877d01460b8c1b48b170e4a113c5248051014a2d22051c09d06d22c5c39288e1029e17743f587ef1d8201445a48043014629243be844f014b31343658ce30191028e006800b01fa0f4416c88e1029e177404e87eb1d82158c02880a31df21452051c00d001603f41e882d911c2053c04e85dd0fd63b042b18ef913a10276470814f01463d6c006809c8147003400580419072029413a401d801a01042ee88e10f8e2b048a4860a801f003c006801d00830104051401d91c2177400e8363001a0da4488836d2366002a00ec83115fe219c5a4400f8b0a1a4c05488e10bba452405880c9001e02ac00e400f8b0a1a4c05880c90bba45241b1800d001625545b2827505c601444708711001e16dc09981e117be0fbc6b98338816317741b1800d001625545b2827505c620cc1b58311001e093c56f813303c20fbc5ef40ab989a0142054c0a91c2a219417680510bc21a4c0068497215e08fc1b5839b15ea0322054c0fd001a002c47085dd01520bbc56087eb15fe0d041e880c901fa003400582d90d2616144ca890f21e2369c73b89a48153238407e869301520144006800b054a158a054c00d0147002c674895480e700044ed4053801a002c5ee80fc80873b34732845f035a2b42016c3151135007e2d181ad0b4d006e4098116801f0b8c4ac85431e1d0036021800f01fa02ac028802f05a2007c039800d005a238403980a9003e003c006801b014603cc0298a3d22f242da051c00d003e003c0f5907e80a702ac02880431a2a02c430c86330c3e03240558051001a007c0548043073a014c00780fd05a22ddc3cc8515101e028c1a185370a6a158c57280f5058a0cac109831e816302ac028800d038d02ae054800f01fa010c168801f00e6003408580ab003603244ca80f30a66303a054c0a900860bdc00680b10bb202d41ba88a8816b007c052804301622c64392800d016a27345bb82450ad902d606480b116321c94039800d001e03f405a8533077a28a205ac01f0086003c07e82d1001a303a058c0a5005e007c021800f01fa0b44039800d005902a602180a5005e007c00780fd05a201cc0068bb7005b00b45a08b348087010c052802f003e003400780fd1d5e27944f189db16321c9466889be8087010c0858051005e42c447089da80870034039800f01fa010c0558225019227744f081db08e1010e054805100a60da405880431065014e017800d005a257a021c00f003e01cc02880af001a1c9483f801b1a4e42dc05880fd1f623d7c12280430f32158c3e980c900a616dc66e8db281630144017801f0bba3602056c1e3195502a600f8f5a81370a7c028407380e6219460480738ba2007c006809b107202ac11291470766216c625884b1a8e029408a8c2d18b6324c29e828b00e623a407884888137007c028802f1b02026c58c8725001a4324028801f16ee113a04dc00d21921e6402880430192026c54080a2813702c4006800f00e6377425b86851b0a0ebc12c8357072101ce29e800f05e22e8c5914043801a014412280d5003f003400f824500a21db46a3401f8086238400f4043813601cc021801f001a01442ee873f015214fc25b849720aa017c02d81c71ebe0a6c4748619028502a60a7807300a2010c006800f0192071c67c8de91b26278429986cf0b99028e29f85e121960f2204dcbdb003d01ce39f8b19003d010e14e801f803e00bc028810b014a00b4006885b0766045200fc00f003e00d674c873f10ca049c6a5401f805a003c07e8b411426007c27a90f51baa34d200fc01113b6271400684d1143500465f48028801b007c4338035003e02940178011001a2862008c01f014a00bc0088035178a38d200fc035005a032400780fd00860144017890b142e271400f809b13b623b4168855f07520e9c36b827118aa0134039401f806a00b40218051005e286450b80c90152007c65d8472803f00d40218051005e286400780a300fe08b40568a13005a271407e809b13b60d0c16888ed142e03246b6836f060a0e9c24b9049003d02b636f8035008601440178a17005a03243ed88cd201a02a63dc858919f1028e36f8035005a1cfc3e486df04ce23f461e80e8813700d401682e5075a3514070897f076e0e4412880e30312005c0d880d08093225c04d40439a8e010c112810b006a00b454787910f2602a442d87a50c32064c0c68049102e127c1cb8c350a521f6c3aa8759005a003c1ab8dc90d12265404087e106da41248ad86990416142448c84c70a0d01263c8885b0f4a0634547810b001e205405a8755072a0ae405c80a30102))) (q (ReplayFast.packedGroup 6 0x3221b6c00109050d7611c8762868b0cd410882718472098c17641c5842e0bb20a6c107038a438c0a6827103750ce60b380c881ff171407f901f08ce32a47af848709b213dc293430994c6291a167c0211041096601b8344824b19d4092416194fa422419c41539d6a120a092c52d024a0d72082c52d01520d745f0848302a20e5a07ec05f00b60c42024c0190dc211b43ed843a806f0db4082876d06ea21a401b885501f900de082815306ea21a402480a301fa093c60e865905960dfc0e481cf0d7600d40b087c1076210441a0835b015e0104063820106120b3c169848311aa2a6c00a801704b208bc8898036876307243e0802f0daa0f6424188e3205a01021bfc37501fa3074165824f0a5a012430c810502a621a420a887d0832306c02083610a3a00d436380c70b5a159a19ac24704a20182082c375066a04140a9837510d203f4580852306fd04160a9837510d21db4082851d079a1b1407e83ed08062c045bd83b1230613fc27143cd86ea0cd64c780fc820b0db40828041078603f2082c07302a60dd40828483182200d419a86191851041617b839b0092306c0a9837510d20dbc169840b07f600d40e78361195a3c6c1658013079a041448e81ba88170e6c4348b010a46195c36281cf006a0fee31080ae82a70dd443480490eda03f41fd886910aa307435486a502a60b2c2828c1b08290fee580865710990cd63b6838f01f90ade16482b710050b6e434826b03922d42140c51d04c61b12024c345009209140448eb506e9012602480fc824746c4057404986ea0d14434813109060fec028809f014602a43b683810a5a0f440918035039e0a0420584b9099a132c2ad81d1068201243a4880e80930f4429680a906fa05640ab88a705b615ac2b28329066a04942c380488247120c04f837507a21db41a28869070204c41fd8051014602a4091840b05030a0449741238eda0dd41a28483013e0f441fd805110d20e042968131099a132c05783490ad615940918328881714b4453880f0dba1d241f2837c8813000404443fb86ea1db407e86790689050e0518143005d0fbe10d910887d3092417a43bb85660eea1f1cda700e50f26039813512a10f0640686ea86eb1db407e834506ea120c42f8cfe877b0f641c882091d52104467e860887770a0c03040ad876e30d4056439d8b5a393402943998e5602ba1cace0101450e3e42f8af6871b1cf413d438b84e208b40094389866e0e0e63380348703213c426828316010cde39e8336843b080405741df83f608740ef437581fa1db41a2827503bb217c0ee436d81fa2c74028436b85a638021b4ce2500e50d961768d0301910d8e60f8af123560b621aec35d093617ca1afc45508510d764078be105be0f921a2c0a30ede02721a1c35d00350cde2338bfd12610cc6371822913d90ad64cf82b50c0500163958004803b203400e40b788da02da18bc6e5062d0ba640582e883db0f640f640438b8a010a13dccc704f5066602d8198801b11cc006432f90263352195c5ed0d210c762f68660862b17b434643118bda198a177c5ed0cbd00562f68014802f17b400b40c98c2a0322176c60f01910b6630880c882df05bc06442cd8c8e032215cc64b01910ace32780c8854b181c064416782ce03220b6c16d01910a7630680c88517192406442838c9a0322138c687019109ae33f80c884c719f406442538cf60322128c6450191093e32180c8848f1904064423f8c7e032211cc4b1019108b634280c8844b128c06442198966032210bc4ab0191084663580c88417151406441ef8a7e03220aec73520f10016002815c816f1b9405b41ed86c20b32021c1f7008507ae1b788ca83c71cf41354199833207ba0edcb0f0111021e2eb8086824b14b40f640ef824a03ba0eac6df0f9107464308f28804b0094210412f80be04ba0e1cc750111070680180888373306c1fd41af8e7a06ba0d8c6e1201906b6172825083530d6c57d41a78f7e2bca0d2c03f0901067e3df8b24833b175c6ac40e98dbe03a20cac20d1d9d019e13480668327196c37a418ba29602220c4ca750081061e63f8482830b180404441779dde02220bac185015d05a630980c882b7185c0644115813a00bc057872f0229053e19b835b04e900260048eb88287002410c413f8012122a09bc009192904d60049064818b00240624033801200ca098c0090261046e004811a824f002409b411f8012091a053c009014d045e0048d00822b0024544410b8012321207ec0090b3903ce0048e8681e300247bc40e5801241b2070c0091a55035600489788173002475640b580123552058c0091c2502be00489d28157002452140a98012249a052c0090bd5028e0048a50813f00244fe409d8012295204dc00910d502260048a5880e7002451640538012296a028c009143d010600489e8806b00244dd402f8012292a014c0090e8500762f985f9034a3d5a008c0091795003e1788168801b1d940338762801708e420b4009801e002400e800d0016004404f82748023004400e800d00161d040208088803b433c014401180220d8c69e8051005e0034039800a8013003c00e800d01fa002401a8051005e014c27a840b1f99014e007802f1216284c006800b07a20b640578a1700021ecc4a28c5513b60b14156849717d2230c82489ad19ee28742ca8bb9065a) (q (ReplayFast.packedGroup 6 0x27429e80d30b8a01fc0a7cdf5005d01d61ad82e3084e05f202dc10320e207946f9403d98360582014c0c305660392005c00b050600a4520803d00b60f0c27488b480b700a432e89e6807b00a400583b680530a9414180290346002c399839f133e329c15a402982c60a0c15281a303ea002c0f3807500160a0c15281a303ea058c09b8f5f05c625fc19c81e716ee00a402d8193007a07840a7405b98361bf440e843d0b5a123a01ec28303ce00a47af82a506b6068c45d82e30786002c10385491e1e016c1468f0d0222063c0418469097616b401e900683cf002c09b839f05060a940d1813700160a6c11481e71fb6306c8268ca906150a6e1418f5f054a068c45d83c30016081c02f828d031e11bc25d85ad022e2984224829a80eb011403a8308832701d45054163854a064c14181a311760b8c1e1800b120213a43c88f7712fe0344102816309a62eca068c97f01a2081c372805f0ed20bbc10c42b5856a0c3c4cf4427884e11b660d878083271ccc14182a50016064c1cf443b8786037c1458f7683270c2c016c1a31176064c855802c82fb0d6c17184271836063c53e817c884f1b7c4bf8ab5091237ca19cc3d915350a9600582750e660a94141800b067227640108a68867337341cf41c587660f6446a82eb19d63ed454d826700ce05b40b3816f0422004c3c880610dca1d8c28281c482cb23546e28164854b09fc534416585d623541ec83b319d63ed40b98c2d1eee1604224816485070ce4018849081cb1e4436f905d06ba0a0c1528060819f0ecc067404984160e2c072401f84161b7c40b8ecd044e0864236804908fa007a19cc00b06720ede4e8807d017d0ce66d88a688617045c40e42f387660b9425e80c305660a0c03082611f6a0edc1fa8e1685b30a2c0614289840239d42618cd2844708640ad40e5889e0b640b68012816f082c10c80b70875030e1d980c31eee128c10840c38766214c7bb8339043208e43ac82f106ae2a6a03fc6df0e42205c236801e80fb26e42e08a4080cb07bc24d400b84462184005806500fa073c1b081090e12306c6568b3f203101f625d82230016019443080c3131e1964072807f07b20bac03e40e591760d6c0538f0d11ba1522061c4bb0016088c43080c310c222ec0d1835b06163b146f981cd11b9030e5f8807f84fe3f3407285bf05e5019625d886101c2073c1b0830b0b423f342d88fd88017088c25d85ad10c2194c0618289039e0d8403289490d9213dc60d832b00fe002a144c1370606207c13fcfad02e9088e13f82231cba09fc11188610512462213fc027026e12ec13f8e5d10c2029c144c367039e0c2a13fc427097616b4329853d0af210f4144813f14d204dc52789d104fe279a144c65314ee0a22213c1370976109c07080311cb9109e09b86531cba207c1e184271b6110d670c89be818315a421a80c107a90976129825c87fb14a4296825310e5005e430801717e1093e12783fc877314b468f436581f23b9200bc659004e218400b84b883a72e240e943038ca60ff2144c6530605030e430865317e2268c0f7838101860a5c58f8b0106ca304a097caeb21e604bc14440ad8a2e0ee417284b916f245540c680ac899337fc2f9404b8096120a263c517124a0eea0e2c283038913062338bff126112f675382b30506368c68d44bb826e207225cc3b9109d12de09f8820896b2fdc50c430185ae009418086fc86d714b41b544b382da09ac16c430587360c12258ca6b108512be29680108957082c12985a2845712ac11587c5029512b62338e9e845712ac1158cec89571b7c2338bff1c161f6c0a5887284bb082c439401787720b9460e824f158e097400b80d1093d12a609b8892894b09ac00944a382ce34ca007c269001d127e46e80e31bd5109616a842488a712bc229431595c232a42338cc702222ffc18a810f1ebe3dea24dc21908a5125e10b80c90817102c0b68358892b02740518e77015d124e53489e6892304fc246c137103d122e7bb8d3300b611e21b1c1ef06c615f2244c9af094d120620f874e88eb3ea4412429b8b8a03fc014829a84bb09742568d4900290d8e0f7836506c615e200bc0191bd6005c03f8d171a9111c66bf8c230641116e29e9020872b03740b5c44d02d5022e0e785db011504ce79887ff19590496114813280771d1408f839508b6120c01d802f183a09cc3298051049e186410680a9024a01ca1cac45b0262093c32980510a5a1d141ca445b983a1e5c42e8d4e807730743cb885d08b63ad424182d30076010222dc6d5049e194c55f805088b32b5405740659c9e31b40328c3888a71124142444f84720bb2225c3ad05ca0c844bf83b6888300d46338040886f3a2c2d14433965e02aa218c6e71075106612383351fba0b2c3c780cd083110a640986e70dca10ca213d071102a4662210c2170ed100360068a78882f0eb41ae88fd06ae004c0b68c808817059c1fd8c8b02dd0fee10c86e50ec5087e3db821f199d0fb612c811f0df50e5e40986e502de0e5a132c11f188d06ce1ae82171efe032417681b304c90a9613090e106ae0a9479a43cd84720d5a1d8c8fd0dbe11cc3b182390432085c1ab80131f86003a1bfc7ad0aa90d7636f87c306b90996009826501d10dd641e80888283050425e40cf83960acc067419b918a334a067c1671a66066c10880cf0432) (ReplayFast.packedGroup 6 0x9c00a800b0082002c24a4015800e009c00a401f819a105200ac0150146014402080af000e00ec02d834f003d016e05180af000e00ec0a9805784020b4c61d801f9e6200d200ac097002a007c4e789bf138a1b3c62c402386ae004c0e48412803f001c75a8007002a007c192813f1222008c50d852d00ae16b402d8c0e80470c94488801f122a2c6c0118a1880b7073c4308f310a4a1cf40bc8c1d07d63aea011ce010a520e341dc401f800e008c75a801e8047286c4f28b93136d007e19289111ebe001c36789151636387c50c8a130a4a1cf413c4015800e00540e7801f0046270200fc0071d6a001c00a81cf003e008c4fc401f800e00540e7805b0682007a02dc007039e015c02d802313dd016e48a85b112221fdc019c361008d008e1b0801f83a23cc200ac007002a273c4e286cf0a5a203c75a83f0802b09fc00a8a1b136e1cdc4114015800e3ad400a89ad134e0dac4d5401584fe3d7c003873700ae16b407085bf032a23b450c86cf0dfa10f44508920800f001c00f8b1d0016008c00a803480470f0c1544015800e007c02d8b1d0016008c2418015013e00cc1e880af02620d2454b8c9712c201ca02dc007003e0f0c00a8085012e0a2c005809d026e2b8c429809f04b2028c08f805b006a02b4057828b09060d8c45b85c500e502b63d386fb03ea2b9c1fa83e90e99021604280a3023e096405580af002a027c00f8007078602b404e813720be0aa437d80350466369c08a8073114a10f407f40ad963a007a047c72b0ab200ba042c01f00532c74005401f810a014405580af002a027c05480070052075c04e8137011e04c424180ad018632dc01780b7026a014c00f40b7841602da00fc015000e0214028802903ae023c24180a9013e02bc055809d026e02b40618033003e04740f983670c320eec2b3869b04e602ec0bf8b830252205405b8072803f027c01a801f177201ca061c1d7026e0274057809f0a5220242958073016e00bc3d48b5c816f12f436f801f03e60d9c40b88471d9a089c05b83fb08fa11fc0a68d20815b186c296866b17ba09042fa815902ae0e141ea837f085e1f54160837a811f00a400382e5011e12f406182f3108e0eec159836719b208140688b82811f001c042802900a202ac30d852d011e02ec2b3811703e63bfc66c879105de409c068408f8cd6014430d8efd089500a6042811f0146096402880ab015e005404f80a9000e00a404e813700f6023c05681311df619c4285850d0df6229c16e81f9087102b609b83c305ca1bec0fa8cd906360c840718b3307ea1f7c24f84b8811f0214014809d00a202ac05780070786005430d852d0cd6004482f88a505ca0b042218f55020900a60428051002a001c04b8029095d021600a8007005a002c014840d012e02144e789c1138a270c3678df6810b2b3c13b402d8062045a014c40d10be02b2003c02d010a15440208015013e0b44057808f03ae366409b802901aa01cc09a83b305b232e4299802f0dbe311c067876d0f221e4c42380070b5a02d423c848b01b6072c675903d0291001e09a8073015602a400340cf85b20ecc4298619185a0ddc87040078da21b4c1b280070511023e0168041015e02140518037963a00da042c08f00a600b404281d70051023e0168051008202ac0578015013e02140eb8029013a01cc09a80d51dda00d404780cf01ca053a047c52b05a2186c47781071a19021601680510082005404f811f092a316404b40379cee0272016c00b163a002c04b8015027e00b401b85bb1cae271201bc015096d00b6005885f002a27d44f08a1705a2245451f878b19fe034a00ac02d002a0b8c1ad803680eb01147834037806e217c2638f4103ba065c27082ee806f0f0c42f90711b6a06aa00ac02d10be00dc03a808f01ee0ecc1ec88d505d60ce46e68097163a3384042811704fe17f420a82cb04da07c467e900f121a00540cc838f0fe62d6423a408f805a023c07bc02d163a00dc7ae80d3a22241046e8407f8b5a045c1ce8a6d02120d841a68e4480eb00b442f807500fe0ecc1ec88d505d60ce4069836111e6338419f85fd082a07a4165826c80ff00dc022827513b2262c4e14075806e00b458e808f04ea27645018a010042330a01bc02d03ae010408f802d015601d403f81d7006e02bc07b8b1d0712014207bcad5005d01fe03a802d015601cc03f848311aa2c740a8819280ff0da403ac097005b002c09b8165034607d41f6800b02ca0b8c0d181f506b622ec1e181370156027403a802f0f5203dc039802d056a04840288117049601fc1058eda81ef1b3405d83c3015e16147ef86d901ee1fc40f29071087602d401a81e781de3b920f2c58500a601445628bef1805059600580af013a01040b28073005207120b2c00b008202bc04e8165038b39dc0514165801603540e288d502a202ac0b2819380a2186c5a9416587660f6467582eb1f6a05942ef847882fb254401a41639bc2120a083c00b0152186c216880e81a70ecc1de409790be0e043cb8b7907762e3203fc0970c362a7a014c00b015600a403f80510016010406a8dcd0706071203fc0290016034c0b280d48053002c057809d013e053c00580d500fe01441d980ab005219ac296861b0882174c23381630f8634841ab810719d61f6c2d341638dbe12b415783770ed501fe005809f015e)))) (q (q (ReplayFast.packedGroup 6 0x11144a38386803b007417f82fd083e3c7206dc53d01fe016c1ab822d01b50456003804106da0222087c78906a1041e0f7805b01fe0f3406440cd90d2033207fc0ff00b63f0c79a839304c20bc4030821905720322082c0ff00b63cea07fc2cd0f1a125a07bc05b072630d41ab838b01b708e40ad40cd847e094c752404f90d200cc7c186510f1e0b2c02780cd170e0d62027c525009e00ca048cc111e6204cc7c18c1b0f1e0b2c211405981222e5201dc5d70e7a149401d80591f060a5c14888050f8207241a940d78402334a069c0d31b7d005e3b680170489024624680d7001602440f780db1042207c39b89cb071a17044d240e783f61bb4072c2fd080a203a06dcdbf01af002c048823f00761232069c585028a15642e28ae1038e2e2430c87b0818318642ac8ae10b8a074a048c00b0122030440f81370e6e034c67c89ca81a72a0401d40d190d2430c0a540c1800e076a05fc00702ee207a048c00b103e001c3b68177026e09140a28dbf00b321a439e803b0a4a3aec7c1403790d200da01dc73d0bae3cc48c88f5f0f8206bc54582c9002500de2928c8c8017001c005803701e2002c09b8059006e04fc005809d00a2010400380890efa3cbc01d4059801604dc02c403b800e02243be83d3107e120c1cd803a80b3001c01b8089001602743be8051008202a441e80590aba39d405740598c6e1df441e83710aae024417480c08077001c0448059015e41e40514037807600da02cc0e7042233ac13484891c61015e1bf87d4807700ec0058021091900ee003800b031227ac01d813f103a16fc2d889a713ba37342c789d88077124c005c057007600bc0058059027e014402080bf0096033e02080c7806a0d3c05740c3800e102205fc007011202ac05480b180de01ca02bc00700b204fc005803b01120144055862f008202bc1a78035066e014c02b405980760104005805100b2045c02980b1017e00bc05786cd040215c2025cdcd009502fe0038089016f02ac3178145010b096441e4059800e016401780890156010405786cd0c5e19b4100872b14fe203416a82d706e200942b240598082001c04480ab0c5e016404f8085028a071a042c00705a20224055862f22d601ca02cc007011202ac3178057838e051402b8072807700ec042800b0076008474e403b801600ec41084b5000e014c08b8a21142e1cf413d81450416301c50d403b8016245c41085bb1ce1005e3dc83b0801700ec00b804100b204fc005800705a6120c1ec886905f614941a08089015e0d3c01a8f03039e25ac0d284131f86134c05b8c41024d02de117820881630b4c16884831b9a027a04bc399005d016602c803b802e002c01d802f0d9a014404b8553101d025e0058017005e010462280ae80b3005c005802f00760e640208059000e00bc04b80510aba022456282fd1089025e00382d505ae01442b080890f121bdc01283a906190166020802f0d9a087437e403b8016005c01780510082025c1a0813f00b232dc294852b0a5a01cc2e583f9095600ec22f8463021e004c1ef869680b300bc1cc800705f60b5c16a86cd00a2022437e80b1004a1e2402c40b1800e0dc40444097802e002c0178051073200bc04b800700820224058800701121b34558804106e202a465b85310a5e0b145d2831e81631e24056c3a70406376a04bc007005e1b340448041101a02465d2880f1b2e0dc41804017802e002c50c8bf7010b00844ed405b82ce2fac205401780163ea400b8021103d00ce2e58525119e1b2435a814a802f002c7b58fd11cba00cc4d385bf1ed62072005c00b0052005c0288041001601cc295805b027e027c1328007015e1ee436f85250e7a02244348f31004e2a2c5f287fd05920c4401f818d12d2120c6998ee280b71cf4005805b0dbe1ee46cf8f5108c22e0406b8be680b7005c020800b04b2001c0448f3100b618644c3848280b721a4798836103720f640d281a6802f005c01bc03713b5015e3dc86df00ae26446ce40578f721b7c39e8d9d160a118411480d704222a4a00bc00b002e015c01485b10321015e16780168077094c10585a4802f002c00b85b113ba00a65eb873d071a1f040484017817e26fa005c00b002e16b439e84670a4a3fca00bc007002e014400580890e7a119c2e58525095634bc29686251931005e0148017006f39544e24017801605140148017001600dc12284b70b5a119c79784aa806f001c4ff8aa705a20ff44074029802e04fc4ed8f4b134d005e106800b801604fc00b804100a200d404f8e6d015d009e43487b90dbe1cf42928a8b17ca34fc1648061066a073460c82810949005e005813f07ed002e00380e110d2002c044804100a200d403980c7002e1b7c3dc819f1b3a1cf42928c1b08c22c147a887fd045207545f5803902be07240dd81fd04d5005e003805100e600d4063808910d203847af80af069e1cf42928017100a1ff416582c917361e7c02b84df0906144c17583d9002607f400a401790d203843e083e10392005c1358b510c0a0cd200bc0c711bd00560b682db05460cd2005c27f07ed001e00380150606002c0038861002a0f1c127811f002e01442968011000e0054005802710c20f1c09b811f04b231cc0d14027800e40b400a400b800e0054816800a802b001c4308015004e02bc02080370161009e0148015800e) (q (ReplayFast.packedGroup 6 0x40200ec00105c63b6c6bf807922b1002e17b80018042000406780210016000409f8049003a0d0404e8041011202bc06a815d04122cc40dc80a3045205cc229904680b30ebc44440018042007404e810b0001012600e80f10043008404c814e80430164010801d0132279c4ee81750e72024404b827f039e05d400e89e711fe012409f834100c627645988209037207b41148fc302e6411c22684a10509018e0248097068204fc05c877d0bb6154439c8693003a02540f586190c5618a403182bd009a11b446d88c509ca143c063ccd304761f7205cc5db047e018c23682630a321f2a010c01d00b204fc010827f1b9a064c4ec409980420162047ccf9011d025e00e809913ce025c0228434813300846df809784ea016409f8021218e09fa047cf2f142d012600e817f004212c400e8a490092279a025c4b304e2004a024c021155d0076024809700960074024813f02ea01041a78035015602241928341001602e410080e9090637340dc82091fc601cc3df8229208e03f4370846b01661c6c05187251e6d012e00e8049027e008413f834104ea276417582091fc608a482386e103c5012600e808f0082031c0258869011e0104044801d027e002c024836c811f023c06b40919126276a047c0db00160074025814f027e3cc404786192135023e43480908097012c04c802f00e61b3400580ab0082022400e813f02ea09d43958483011e01a4110408f8d9a023c30f853310820be440740998096036c4f1804501322072025c04b01ca010400e8341008e031a072c04b003a0d04023827e80ab0e9402a404b803a039402080c701ca010400e804b027d039600e827f003a04fc6e68f5d01b7008400e40d784fe0072061c5250b96119c7f940c190d230440e785fd029502b60e488690a4a1a0c62e40998e6226fa03bc7311385007603b801d012f002c045c869007501de02c80970001019e1ff849880930f640e7808b06c203ea001c5d70a4a000c8c88f311d4a07347af832b0a022fac6ae80c08003016400e869300820224054800b0aa20004024401f87b231a2000c0590002007402080890152002c2a8801f013a03c43be80ad00ce01dc05782011bb60ea40d18629009a066a03bc6df03de08fc259827101b6004a033c05901120104000801f00ce027200fc01d001621a401d8059008200bc22c8059005e1b34039801d00820224005876d0f121e1c03b85330132203c04480a905a2027c1ec801f0186109412682c4803f21a47c182cb075e007a061c41b018321a42eb8ea50a4a000c8c88f311b2a07341ac8f5f033a08c204cc5330d9a058c020407780b2022400e8041001608fc083836c8003016400e869300820224054800b0aa20004024c40701450006005801d00b2010404480a9000202b402480f1036a03541ab80af0402376c1cd8ceb107a09742e1853d0c3218a431582ad0ada0f545c5809880cf0f4c24140498016007402c804101860122000c00b003a016402080890efa02740008049809e120a00ec01d026e007402c804900e604d40558041011202a40058551012e03a424180fd0166028c08f80c51b2e315468a839b009a0ab446280e70dfe019c04f82d1098a1112033c00b0aa20f6417583910492120200ec05901560104044800b003a02740788115018202ac044809d053e1df405485511b2e315468a883f107a33e415682bd009a0e6c30c8883118a019c04f82d101ae22cc03b87d505420b0a03bc7ad06fe01dc1eb832680cf07bc36f83d905d63b1c675839102da019c0b782671a420bb400981531b35007602c804900e604d4055800b003a03a424180410112002c03980fd0166028c3bd811f0152031462a8d15055a3cdc0fd80e481fb02243b68259002e1b7c3dc861f0a661322074c0c3008100760208089015200bc08a836f003a02cc051800901fd02ce41e8cf90c32041a00ec0890f0e1e243bb825906de1b340548d15055a221c00e809f05a2087c12b880f03be101200ecd150f0e1e241b78551011e187c00e408f83de0412024c059011e02740788041001602bc0e28089013a1df405580b3090614f436f8cf90092036e13380e904322332060c0a3023e1dec3be86fb07ce3632024c83d19f2186402440b381120f4c04e408f80b2010400580c10e4a0e6401780db01fa120c0578201011e1b8c370900915c2119c04f810d22260f141688305016503f602c80411306022206dc14504b101b603681bf08ee1a72060c0590016036c01780fd01460164044800b01822a3207ec0590016036c0a2802e800f001c07e41a3800e0dd20ccc0070639065e0038310832b001c11a40c5800e0312034c00700d1064e003858e8323001c8ae418b800e062a0c4c0070f8d0616003906a82ff001c7ad4179800e31920bbc0071b01059e003818482cb001c0e1415f800e0a620acc007038103c600380f082af001c71b4153800e25b20a8c0071255026e003809a8113001c044414f800e27aa0a6c007137905260038a208267001c5264129800e28ba093c0070f31048600389d4822f001c50840db800e02ac020808901521c0c06d82590146002400080ff8ef61b3462a8d15058e22c45e681d90e99036e00380ab008202242a8811501b633e400380890f0e1e24055861f06de02a468a801d90820b9c44f82c511861b3400e86d7101e) (ReplayFast.packedGroup 6 0x31e06f8000817f037400040b981b2000204dc2e30001023e18d800081070c8400040818646000203ec2e5000101d61da800080ab0eb4000404186ce000201ec33500020b9402d803d042203240258217027900f6000805b04d234cc3738f090f1a1082018c001000a00f410a8030807b000401e8005013600c40008367075a0f6420882a7003d00f6000800500623734072821500e900b6000820b075a0b9407b4005800200f4002802d026e010403e80a7103901060008031008202e40028137007a01540b2407f821608e403b819502f203541a24055800a04dc02a881c80ef1f0c11c894c80ab000403b802d06820b8c2368041017200f428c80e9000a0ac42d684e50106073c3498137083a01fc02a8f4d023227143be883d0c520b1434a88c3018d01fe0a586c10c32071c41e876d021501de0008041007a001403b8379031101de25481768083001409b803d0616001409b839f0002001409b80310ba6267c084833d041e2b5c23184fd0a0a29b440e8fd5098201fc0c2403d800200b403b8db11ebe00141a0807d008200f40834045800205cc1718db50bae025c0438651077e426423081051ab900f60da803c808304dc40e8041008901f6049871106aa0a52020c14f026e36c40498341103a01f4626804080ef00b41a0800101ba00c42ef82a903ee3b040808eff1fba0efc5de816b089a00ec19d82cd0afe01140758ee502710016000800500ee00b2002c005005a0d0404780cb017e00ae0928f5f000203ec07f808107c206a45888039088e118401540cb80020b8c0238049007a1efc237868117fe1f6c09f408f800a00b4065808f014a001205fc0e50009023e002808f017e00b2065c0e5012502fe1a080e5028d023e002802d01ca023c049403d80020b8c01e408f800a036c047402186b22fac4014005800a00b40108093829a0d540904069812619dc54c806881271b342c6845708aa01a640786f90e960b8416f81408043001408b802d0682000408e813302a200c4366802107960de46088f31017a052409481670322199c30c835f0016203c5df8be105c20b7c06540219f5205640008fa90062008405f4005800200b403b802d00d23d7c04980050682057c00cc001037a175c00c8f830ca20efc58890990306306c102857708ba01e200cc00110d23a9404b80191b2a06747ee90ab030501a60b080051e621864016883d000218644348341039e0b8c3b6806902c6134c615841307c20d6466f876682c700041e5800705c63f7458881970862306c06c8ab512fe0c8a0b0c001005a01dc0168341000a02f4049815702bf0384783415d800202f406782e310d20b24165814b066a01845a882db0806004c1128e1702d1055e000823f03de175c04b85790afa113485540bd800206f443481cf1e36052c3628247066a3f7416580bc8297098c2524093800200b403b8005005a0d040318071800202e47af80490b9602b485f89210296001c26e8fdd032e024c038414b8002172c05690bf01723d7c4908869119e2dfc0a58c1b0d2e2c442238548800b001403a41538416020c116823902b6113c0af818d17d63f92002c0051e0d053e4e5835513650266000908903510016000802d000a01de0188db08087010c000400580ee00b404c83410082161403f89b511ee26cc4d286cd0c3e19b43d98af518aa0ab416288c7000a0e1c061c80f06e60f0204cc3550b82272a03fc00105c600b41a08021133e042419e82b515ae01fc27e850506363f541cd8069107d010600082e3041601fc76080411b6a3f7484c8061051a063c1168dfa80ef026403b881c813302640c340298052030a086c1ef021902fe0c5881c805b00b405f4147828e04940b9414780020d6c09d812a81af18ac06b413f849600041ad82e306762c1c2d583e11a3904ae65a800082331df4729405f80021b7c02f876507f625fc766911d01be121403c41159dfe0002085c00106b60b8c085835d08d90446000820b0f721b7c086868b025606c410c82af15650436137800080bf07bc36f805f059a06ca085c00106b60b8c1ae8c1b03523f6c53e816111e608a40098211007206dc11141078bae049404b91591f06194403c8577077e42642308487020b1ae435d82aa81fb14f4570822b0222348418a402d805a1232074cc7d140100ee0008f83072a0182016c001172a00b4074803110d200ec07e40ff8e7a1f042a38a8b02ae0b2416580610026137c28940c38e7a030a074c02d172a21a401d80e5041a0fda016c001172a03a4016800101ca03f60538820814b0004072808f014a1cf4171835b06623d7c0d7814681f7000439e82e306b60cc436f8d9f033e090c23080390351023e000873d05c60d6c19880e5028a0914047824b066608b40d440e981a62e52073c00101ca1cf4171835b066205c4276819f040e0a340c740e580020b8c1a181e281b740242ac40d7874a211206ac08104c62f540b440cf800221a41ad805d039a09445888281183502e67b9800080ef01dc50440998002281c2e08ec11355025e00085d7060d024600589050302237a016c02d1041018e000820b0b960fe485f84aa809321a4000853d0b86096c1fc804918360f7c3408b7f200e135c32882052131012600081bd06b614f42e1825b1fb62c4402f811909ae0adc0a54041859a1bd2010c001056a))) (q (q (ReplayFast.packedGroup 6 0x2404f80ab000e00d400c80731b4e0014018805b0006003405580170166028c1b78c55107a031431a800b04e607bc0bc814d029e059200cc031000a003402a80090156001c001853d02c2096467c80018a7a05840bc814d15c21b84000400d801a003e0458002801b001405780ab0906001c01a8009013e04c41a4800f001a3bac039400f8062016c1a483d1064e2f8c62a80950f66084c07682ad058a0e1c1ea8bdc801b001c001811100621714089828702cd002600380030192051c00180c9021614f40954007800a00c40a880ab008202fc0018105000e187c67c8841038e1db41cd87b908f6040a003c03101ca001c41f839b0279001e00280030eda09643dc805e800700140178009001a21a400e80af0e56000c0078007014600640374007800a01cc33a805110d2006404f817d0292149402a807d10d201047818c110046001c28284fd02ee32c402e813e8033015406483d902b2007c7638411082625fc0718168801f0024001800d003a001401780af0e5601540608f5f001e028c016806e801f172c056852500aa21a40a480d10066004c363800708c6073403084dd1241000e002802f0012003400e80af0e56009400c809f00ee149403e8869000635fc7c18655001e0b2c0104025800a00bc057872b009e012403780a2803b00140068009005e1b34241801d00a214b4057803d004a011c01f8010808f00140398675005e1cac028852d006a03841af80470b1a115c7ef8ee50db203ba023c005005e01cc33a835f0d9a1ed43db80f305be079a01fc52510d23c0c6088007007d00960028031005e1cac02880a304b2050c17082df0cda2ec406b8024807f026c01f8be706b100fe064809b10d2011c5f581a5007e02e460d8177010213f4290404790d203240e78f1b02c6134c7f2403d800a02bc0048483001a00bc016809f07a2086c0238b44805b0324038401d800a0034004802f0d9a00740398533002200660a88f5f00310076002800d02a200d4241802f0092027c0988122801b00c402d8005001200bc055861f0cd60074016836f001a01445978c55120a1e24005817b17c1003600280ab0d9a039409d8035013e02bc3958b5d0f460f8c01e85c5001900f665d8030801b14f402a8149001a1b940b78133001e25fc009806b0ecd00b60028009005e00b4002803100a214b424180ab0c3e1b340618840805b00142418009005e1f44057802d013e04c408d91b10a6600d403980dd02da045426e8198805b001401880af015600bc0168035011a0472016c0050062016c39584830cd6187c366803d19f221043c48787074a0b147ef86d90e0e0e1c275802c807b001401884830cd6187c3da87b7005a33e4018402d8062016c3c487870f6601b4087401d800a02140184009800a00bc00e803d000a00b4028801d005e1b342418009013e04c405780f3000a00bc10d83d1064e011e1a08349008e00d2004c05b000a120c0168051003a00bc36680c9017a024c0518259001202bc395806300e603842958068812703240af80cf10d205cc16d815d004100b6002801d005e00b401ec03d014602bc09d872b00df334404f402d800a0074066807302a200d40178157013e04c41f780ae803b016c0028031005e02ac00e809300a218bc0378073005a071a049c005003a00bc09d809f015e1cac097807799a2028a00ec0050062016c055802f0d9a120c00e809f026201dc02880af0e56086c037880f16ba1c2c29780930f6a2e7a049c03118aa0226018805b0f0a02541564077800a0074098809f090600bc057872b043646c401a80eb00e6046c196858b16e50076018805b000a02ac017801d00a202c4002803101560074028862f038e032404d80770252026460d81170d2e041a03bc7bb02a50076002802f000a02bc39581ef0136032403b801d014501de074803080eb07bc06d80f7059a037a02dc005015100c604480058126016c0b88137006204e400280550116039c6d880d280b700c409c80a700b60a3a033c0bb0105016e002805500620d2c0a0403d807a01d402d404b8dbe052403e806702ea012c6d4833500ee0d5a02dc07d00b6028401e401981920062049c1210062024c72b401587ba0052033c055042209a46998ceb053a129c1ab400d87fe0034239835702ca031c033416b8dbe14f40a6816a82e30014018813b231104be0f7807d00aa05e40b8897f025d043e0878312827300c4002813b1b622e52007c05502720f74007413b80aa007c4bf813a82930f6c133814882f301f40f78816825f1b9c1cb4001825e00020bbc431000105d620b800082e71064000417188e20002006c00d000105be214800082db116c000401b803600020b5c8b9000105a61a3800080d701ac0004167860e00020b2c40f0001058612f800082bf06f40004159842a00020a8c3cb0001053e21f8000829b2ea4000414985ea00020a0c1830001040e0818000827f0e84000413d8552000209dc4ed000104e60d6800082670c5c0004129867a000208ec4e9000104663f48000822f06a4000410b8276000203cc07900010406080800082133b3400040a7814e0002083c24b00010416197800081ef364400040eb9d820002005c00b075503a6605800081cb3ec400040df9fba000206ed01f0001036e838800081b336d400040d592b20002064c35b0001) (ReplayFast.packedGroup 5 0x60038005000600c40088017023e000402880af026e2ac437d81ff0026001c001803100b62a348688639001500060078003000a004400380170906015403e811f024e005404f80e5006a000403980f5015e04dc1a486fb03ea002400781ef047e12cc03e80550106031c0a7808f0bae021c04b82bb208a2f4c0a5851907e500260018007000a00340088013006a01ec05a87d5047a002200bc0070062016c008800d000a004c001811f00f6068441e8671085612fc8688095074a013446b849d09ce04dc3e940158006004c01880c9013604dc0744013800e00140514011800e09140184007801a0014018877d002a00440018031001a00140078015002601f40b58073002e02ac2eb877d026e02bc072813b006a3d7c04f834900320f3c1ab84650a32121c21e8007152d006602a85d700fa01646758400802b00540078005001a00c402880130efa012c2194015801e004c36f8178802700340028031002a01443be8f2f00060014018805b001a005402884830efa04dc0578745003201cc29582bf0026027c09883d1101e1b44369863701121e1404a888706320af412a80f906fa0cb41948155046e015a009c003001e1b7c04d80c9003601fc60d846d022e29f409288f30296004c108815b043200e200dc00d000a00c4028877d086500660068031001e0014028877d04ba10ca00ac00d00060014018805b002a120c3be8137015e1d1400c809f02620f4415f801b00e6068c70f883f0c5618a436886d307460ab41f288870d41006e00786df0a7a010c40b4019800a003c001809b01fa032406c8017015600640928f5f01aa011403c401982020474149803a802f00346268030802b003c002848300ca042400a807500690056007800500ca04240b58073021a027c45b80ae801f000c00280f0801b000c002809c800f202c37c4003800a00c4003800300a23cbc0064003800a000c12c87b90eda00dc002803100b6003c12c87870f12001c028800d000602ac0a2807300a6005c1b78090801f003c0068031000a001c008cf2f00a1003e002800301f60962006c0050036001c028801900e614ac007800d00061cf4013811f1ebe046407f80150021006e00780410a4a3044798896b0295006600780290005003e002800700a2003404f800f006a0f2401880050006001c05b8050801f001401880030e7a001c02880ab0c5e010400d800f00e604d4029852b1806163405d8451002e0154040871f03c238fa00bc005006214ac31781310ddd003e2e9820b08ce10da006c0030192003406580bd005500360188007014a000a003c00f000d00260188f37025a07d40334007800a)) (q (ReplayFast.packedGroup 1 0xc018805b000a00440098009000204dc08f8a8d21a218ac314800b04fa1bea004c003000a001c00880310026003408f800100f6068441e85ef0ce1) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473645 : (runProg 6 (evenMask 217) (s2473645,get4 s2473645 0) p2473645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h50 h58 h59 h61 h63 h64 h84 h96 h100 h114 h122 h123 h125 h127 h191
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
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
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2473645 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z2908,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u50 Z860 50),Z4079,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u96 Z1626 96),Z2306⟩,⟨⟨(R u71 Z312 71),Z3375,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1077 6),(R u100 Z1842 100),Z2413⟩,⟨⟨Z503,Z3908,Z503,Z503⟩,Z1277,(R u71 Z2002 71),(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨(R u6 Z650 6),Z3993,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1457,(R Z2168 u122 122),(R u50 Z2766 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z921,Z4121,Z921,Z921⟩,(R u1 Z1649 1),Z2333⟩,⟨⟨(R u1 Z377 1),Z3469,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1118 7),Z1879,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z530,Z3930,Z530,Z530⟩,(R Z1320 u122 122),(R u100 Z2049 100),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z697 7),Z4011,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1488,Z2214,(R Z2805 u114 114)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z973 u148 148),Z4143,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u50 Z1701 50),Z2357⟩,⟨⟨Z431,Z3633,Z431,Z431⟩,Z1176,(R u6 Z1915 6),Z2483⟩,⟨⟨Z566,Z3948,Z566,Z566⟩,Z1375,(R u121 Z2098 121),(R u100 Z2690 100)⟩,⟨⟨Z752,(R Z4033 u84 84),Z752,Z752⟩,(R u96 Z1519 96),Z2242,Z2839⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u96 Z3306 96),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1039,(R u100 Z1775 100),Z2379⟩,⟨⟨Z468,Z3749,Z468,Z468⟩,(R u57 Z1235 57),(R u70 Z1951 70),(R u121 Z2528 121)⟩,⟨⟨Z609,Z3970,Z609,Z609⟩,(R u96 Z1407 96),Z2132,Z2745⟩,⟨⟨(R u65 Z821 65),Z4055,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1566 96),Z2265,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2926 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z895 u84 84) u114 114),Z4084,(R (R Z895 u84 84) u114 114),(R (R Z895 u84 84) u114 114)⟩,(R u96 Z1630 96),Z2315⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3382,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1091 70),(R u100 Z1848 100),(R Z2429 u127 127)⟩,⟨⟨Z510,Z3912,Z510,Z510⟩,(R (R Z1293 u58 58) u154 154),Z2011,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u70 Z664 70),Z3997,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1465,Z2179,(R u50 Z2771 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3096,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z939,Z4127,Z939,Z939⟩,(R u1 Z1656 1),Z2337⟩,⟨⟨(R u65 Z399 65),Z3500,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),Z1884,Z2465⟩,⟨⟨Z540,Z3934,Z540,Z540⟩,(R (R Z1345 u59 59) u155 155),Z2064,(R u50 Z2649 50)⟩,⟨⟨(R u71 Z717 71),Z4017,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1500,(R Z2221 u123 123),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3200,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z4154,Z1004,Z1004⟩,(R u100 Z1721 100),Z2361⟩,⟨⟨Z440,Z3644,Z440,Z440⟩,(R u96 Z1198 96),(R u6 Z1923 6),Z2487⟩,⟨⟨Z576,Z3952,Z576,Z576⟩,Z1383,(R u121 Z2106 121),Z2707⟩,⟨⟨(R u96 Z775 96),(R Z4039 u84 84),(R u96 Z775 96),(R u96 Z775 96)⟩,Z1525,Z2253,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u96 Z3310 96),(R u7 Z292 7),(R u7 Z292 7)⟩,Z1048,Z1783,Z2383⟩,⟨⟨Z473,Z3866,Z473,Z473⟩,(R u121 Z1252 121),(R u7 Z1965 7),(R Z2537 u114 114)⟩,⟨⟨Z618,Z3974,Z618,Z618⟩,(R u96 Z1414 96),(R (R Z2141 u58 58) u170 170),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z830 65),Z4060,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1614 96),(R u100 Z2269 100),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2942 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,Z4088,Z899,Z899⟩,(R u96 Z1635 96),(R Z2325 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3413,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1099 70),Z1852,(R Z2434 u127 127)⟩,⟨⟨Z519,Z3920,Z519,Z519⟩,Z1298,(R Z2034 u36 36),Z2624⟩,⟨⟨(R u70 Z673 70),Z4003,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1476 u125 125),(R (R Z2193 u59 59) u171 171),Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3101 u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z948 u84 84),Z4132,(R Z948 u84 84),(R Z948 u84 84)⟩,(R u65 Z1673 65),Z2342⟩,⟨⟨(R u65 Z408 65),Z3524,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1150 71),Z1892,Z2469⟩,⟨⟨Z554,Z3940,Z554,Z554⟩,Z1356,(R u57 Z2074 57),Z2656⟩,⟨⟨(R u71 Z726 71),Z4023,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1510 96),Z2226,Z2818⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3207 u122 122) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1022,Z4159,Z1022,Z1022⟩,Z1746,Z2366⟩,⟨⟨Z450,Z3665,Z450,Z450⟩,(R u57 Z1220 57),(R u70 Z1938 70),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z580,Z3960,Z580,Z580⟩,Z1390,Z2117,Z2727⟩,⟨⟨Z787,(R Z4044 u84 84),Z787,Z787⟩,(R u63 Z1547 63),(R u100 Z2257 100),Z2859⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3319,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1056 u69 69),Z1798,(R u63 Z2390 63)⟩,⟨⟨Z480,Z3900,Z480,Z480⟩,(R u121 Z1260 121),(R Z1979 u167 167),(R u50 Z2548 50)⟩,⟨⟨(R Z627 u69 69),Z3980,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1433,Z2154,Z2755⟩,⟨⟨(R u65 Z837 65),Z4067,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1618 96),Z2283,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3052,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,Z4117,Z905,Z905⟩,(R u96 Z1639 96),Z2329⟩,⟨⟨Z368,Z3441,Z368,Z368⟩,Z1105,Z1866,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z525,Z3924,Z525,Z525⟩,Z1312,(R u100 Z2042 100),Z2639⟩,⟨⟨(R u70 Z679 70),Z4007,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1480 u125 125),Z2200,(R Z2800 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3158,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z960,Z4137,Z960,Z960⟩,(R u65 Z1682 65),Z2348⟩,⟨⟨Z417,Z3583,Z417,Z417⟩,(R u71 Z1156 71),Z1905,Z2475⟩,⟨⟨Z560,Z3944,Z560,Z560⟩,(R Z1371 u123 123),(R u57 Z2081 57),Z2665⟩,⟨⟨(R u71 Z732 71),Z4028,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1514,Z2233,Z2833⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3302,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1032,Z4165,Z1032,Z1032⟩,(R Z1768 u36 36),Z2371⟩,⟨⟨Z459,Z3689,Z459,Z459⟩,(R u57 Z1229 57),(R u70 Z1946 70),(R u57 Z2503 57)⟩,⟨⟨Z599,Z3964,Z599,Z599⟩,(R Z1400 u32 32),Z2124,Z2736⟩,⟨⟨(R u1 Z804 1),Z4049,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1561 96),Z2261,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3327,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1067 6),(R u100 Z1835 100),(R u63 Z2401 63)⟩,⟨⟨Z490,Z3904,Z490,Z490⟩,Z1270,(R u71 Z1994 71),(R (R (R u50 Z2562 50) u58 58) u178 178)⟩,⟨⟨(R u6 Z638 6),Z3984,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1451 u61 61) u157 157),(R Z2164 u122 122),(R u50 Z2759 50)⟩,⟨⟨(R u50 Z849 50),Z4072,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u96 Z1622 96),(R (R Z2301 u61 61) u173 173),Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2909,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u50 Z863 50),Z4080,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u96 Z1627 96),Z2307⟩,⟨⟨(R u71 Z313 71),Z3376,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1079 u150 150),(R u100 Z1844 100),Z2415⟩,⟨⟨Z504,Z3909,Z504,Z504⟩,Z1280,(R u71 Z2003 71),Z2594⟩,⟨⟨(R u6 Z651 6),Z3994,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1459,(R Z2169 u122 122),Z2767⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3076 u58 58) u59 59) u188 188),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z924,Z4123,Z924,Z924⟩,(R u1 Z1650 1),Z2334⟩,⟨⟨(R u1 Z379 1),Z3470,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1122 7),Z1880,Z2462⟩,⟨⟨Z531,Z3931,Z531,Z531⟩,(R Z1321 u122 122),Z2051,(R Z2646 u123 123)⟩,⟨⟨(R u7 Z700 7),Z4012,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1490,(R Z2217 u123 123),Z2806⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z974 u148 148),Z4144,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u50 Z1710 50),Z2358⟩,⟨⟨Z433,Z3635,Z433,Z433⟩,(R Z1184 u32 32),(R u6 Z1918 6),Z2484⟩,⟨⟨Z569,Z3949,Z569,Z569⟩,Z1377,(R u121 Z2100 121),(R (R Z2695 u84 84) u114 114)⟩,⟨⟨(R Z760 u32 32),(R Z4034 u84 84),(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1520 96),Z2250,Z2844⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3307,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1041,(R u100 Z1777 100),Z2380⟩,⟨⟨Z469,Z3756,Z469,Z469⟩,(R u121 Z1246 121),Z1952,(R u121 Z2529 121)⟩,⟨⟨Z610,Z3971,Z610,Z610⟩,(R u96 Z1408 96),Z2135,(R Z2747 u125 125)⟩,⟨⟨(R u65 Z824 65),Z4057,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1571,(R u100 Z2266 100),Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2927 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z896 u114 114),Z4085,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u96 Z1631 96),Z2317⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3384,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1093 70),(R u100 Z1849 100),(R Z2431 u127 127)⟩,⟨⟨Z512,Z3917,Z512,Z512⟩,(R (R Z1294 u58 58) u154 154),Z2019,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u70 Z667 70),Z3998,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1466,Z2185,Z2781⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3097,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z942,Z4128,Z942,Z942⟩,(R u1 Z1658 1),Z2339⟩,⟨⟨(R u65 Z402 65),Z3517,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1144 71),Z1886,Z2466⟩,⟨⟨Z542,Z3935,Z542,Z542⟩,(R (R Z1346 u59 59) u155 155),(R u57 Z2067 57),(R u50 Z2651 50)⟩,⟨⟨(R u71 Z720 71),Z4018,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1502 u32 32),(R Z2222 u123 123),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3204,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1006,Z4155,Z1006,Z1006⟩,Z1724,Z2362⟩,⟨⟨Z442,Z3645,Z442,Z442⟩,(R u96 Z1204 96),(R u6 Z1924 6),Z2488⟩,⟨⟨Z577,Z3957,Z577,Z577⟩,Z1384,(R u121 Z2107 121),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u96 Z777 96),(R Z4040 u84 84),(R u96 Z777 96),(R u96 Z777 96)⟩,Z1526,(R u100 Z2254 100),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3311 u127 127),(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1051 u69 69),Z1784,(R u63 Z2385 63)⟩,⟨⟨Z474,Z3868,Z474,Z474⟩,(R u121 Z1255 121),(R u7 Z1971 7),(R u50 Z2544 50)⟩,⟨⟨Z619,Z3975,Z619,Z619⟩,Z1417,(R (R Z2142 u58 58) u170 170),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z832 65),Z4061,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1615 96),Z2272,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2943 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z900,Z4113,Z900,Z900⟩,(R u96 Z1636 96),(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3415,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1100 70),Z1860,Z2435⟩,⟨⟨Z521,Z3921,Z521,Z521⟩,Z1301,(R u100 Z2038 100),Z2626⟩,⟨⟨(R u70 Z674 70),Z4004,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1477 u125 125),(R (R Z2194 u59 59) u171 171),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,Z4134,Z952,Z952⟩,(R u65 Z1675 65),Z2343⟩,⟨⟨(R u65 Z409 65),Z3546,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1152 71),Z1895,Z2470⟩,⟨⟨Z555,Z3941,Z555,Z555⟩,Z1360,(R u57 Z2076 57),(R u50 Z2658 50)⟩,⟨⟨(R u71 Z727 71),Z4024,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1511 96),Z2227,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3209 u122 122) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1025 u5 5),Z4160,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1758,Z2367⟩,⟨⟨Z451,Z3666,Z451,Z451⟩,(R u57 Z1223 57),(R u70 Z1940 70),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z590,Z3961,Z590,Z590⟩,Z1391,Z2119,Z2729⟩,⟨⟨Z792,(R Z4045 u84 84),Z792,Z792⟩,(R u63 Z1549 63),(R u100 Z2258 100),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3320,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1057,(R u100 Z1828 100),(R u63 Z2392 63)⟩,⟨⟨Z481,Z3901,Z481,Z481⟩,(R u121 Z1261 121),(R u71 Z1988 71),(R u50 Z2551 50)⟩,⟨⟨(R Z628 u69 69),(R Z3981 u84 84),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1434,Z2156,Z2756⟩,⟨⟨Z840,Z4068,Z840,Z840⟩,(R u96 Z1619 96),(R (R Z2297 u61 61) u173 173),Z2898⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3072,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z907,Z4118,Z907,Z907⟩,Z1640,Z2330⟩,⟨⟨(R u1 Z370 1),Z3443,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1110,Z1869,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z526,Z3927,Z526,Z526⟩,(R Z1317 u122 122),(R u100 Z2043 100),(R Z2641 u123 123)⟩,⟨⟨Z682,Z4008,Z682,Z682⟩,Z1481,Z2201,(R Z2801 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3178,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z962,Z4138,Z962,Z962⟩,Z1687,Z2351⟩,⟨⟨Z421,Z3602,Z421,Z421⟩,Z1158,(R u6 Z1909 6),Z2476⟩,⟨⟨Z561,(R Z3945 u84 84),Z561,Z561⟩,(R Z1372 u123 123),(R u57 Z2083 57),Z2678⟩,⟨⟨Z735,Z4029,Z735,Z735⟩,Z1516,Z2235,Z2835⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u96 Z3303 96),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1034,(R Z1769 u36 36),Z2372⟩,⟨⟨Z460,Z3690,Z460,Z460⟩,(R u57 Z1231 57),(R u70 Z1947 70),(R u57 Z2505 57)⟩,⟨⟨(R Z601 u5 5),Z3967,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1402 96),Z2126,Z2738⟩,⟨⟨(R u1 Z806 1),Z4052,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1562 96),Z2262,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3352,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1069 6),(R u100 Z1837 100),Z2409⟩,⟨⟨Z493,(R Z3905 u84 84),Z493,Z493⟩,Z1271,(R u71 Z1997 71),(R (R (R u50 Z2563 50) u58 58) u178 178)⟩,⟨⟨(R u6 Z641 6),Z3985,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1453 u61 61) u157 157),Z2165,(R u50 Z2760 50)⟩,⟨⟨(R u50 Z854 50),Z4073,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u96 Z1623 96),(R (R Z2302 u61 61) u173 173),Z2904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2910,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z876,Z4081,Z876,Z876⟩,(R u96 Z1628 96),Z2309⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3378,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1086 70),(R u100 Z1846 100),Z2419⟩,⟨⟨Z506,Z3910,Z506,Z506⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z2004 71),Z2597⟩,⟨⟨(R u6 Z653 6),Z3995,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1460,Z2170,Z2768⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3078 u58 58) u64 64) u188 188),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z935,Z4124,Z935,Z935⟩,(R u1 Z1653 1),Z2335⟩,⟨⟨(R u1 Z385 1),Z3472,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1124 7),Z1881,Z2463⟩,⟨⟨Z537,Z3932,Z537,Z537⟩,Z1322,(R u100 Z2054 100),Z2647⟩,⟨⟨(R u7 Z701 7),(R Z4015 u84 84),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1491,(R Z2219 u123 123),Z2807⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z975 u148 148),Z4145,(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1715 u36 36),Z2359⟩,⟨⟨Z434,Z3641,Z434,Z434⟩,(R u96 Z1191 96),(R u6 Z1920 6),Z2485⟩,⟨⟨Z574,Z3950,Z574,Z574⟩,Z1378,(R u121 Z2102 121),Z2700⟩,⟨⟨(R u96 Z771 96),(R Z4037 u84 84),(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1522 96),(R u100 Z2251 100),Z2845⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u96 Z3308 96),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1043,(R u100 Z1778 100),Z2381⟩,⟨⟨Z471,Z3823,Z471,Z471⟩,(R u121 Z1249 121),Z1958,(R u121 Z2531 121)⟩,⟨⟨Z612,Z3972,Z612,Z612⟩,Z1411,(R (R Z2138 u58 58) u170 170),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z826 65),Z4058,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1572,(R u100 Z2267 100),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2928 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z897 u84 84) u114 114),Z4086,(R (R Z897 u84 84) u114 114),(R (R Z897 u84 84) u114 114)⟩,(R u96 Z1632 96),Z2320⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3385,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1095 70),(R u100 Z1850 100),(R Z2432 u127 127)⟩,⟨⟨Z513,Z3918,Z513,Z513⟩,(R (R Z1295 u58 58) u154 154),Z2025,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u70 Z668 70),Z3999,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1468,(R (R Z2191 u59 59) u171 171),Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3099 u122 122) u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z945 u84 84),Z4129,(R Z945 u84 84),(R Z945 u84 84)⟩,(R u1 Z1659 1),Z2340⟩,⟨⟨(R u65 Z403 65),Z3521,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1146 71),Z1889,Z2467⟩,⟨⟨(R Z551 u140 140),Z3936,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R Z1348 u59 59) u155 155),(R u57 Z2070 57),Z2652⟩,⟨⟨(R u71 Z721 71),Z4021,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1508 96),Z2223,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3205 u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1009,Z4156,Z1009,Z1009⟩,(R u100 Z1730 100),Z2363⟩,⟨⟨Z443,Z3651,Z443,Z443⟩,(R Z1212 u84 84),(R u6 Z1925 6),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z578,Z3958,Z578,Z578⟩,Z1385,(R u121 Z2109 121),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u96 Z781 96),(R Z4042 u84 84),(R u96 Z781 96),(R u96 Z781 96)⟩,Z1532,Z2255,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3317,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1053 u69 69),Z1786,Z2387⟩,⟨⟨Z477,Z3896,Z477,Z477⟩,(R u121 Z1257 121),(R u7 Z1976 7),(R u50 Z2545 50)⟩,⟨⟨Z622,Z3976,Z622,Z622⟩,(R u96 Z1420 96),(R (R Z2143 u58 58) u170 170),Z2753⟩,⟨⟨(R u65 Z834 65),Z4063,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1616 96),Z2276,Z2894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2944 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z4114,Z902,Z902⟩,(R u96 Z1637 96),(R Z2327 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3417,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1102 70),Z1863,Z2436⟩,⟨⟨Z522,Z3922,Z522,Z522⟩,Z1303,Z2039,Z2627⟩,⟨⟨(R u70 Z676 70),Z4005,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),(R (R Z2195 u59 59) u171 171),Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3103 u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z953,Z4135,Z953,Z953⟩,(R u65 Z1676 65),Z2345⟩,⟨⟨(R u65 Z411 65),Z3550,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1153 71),(R Z1900 u69 69),Z2471⟩,⟨⟨Z556,Z3942,Z556,Z556⟩,Z1365,(R u57 Z2078 57),(R u50 Z2660 50)⟩,⟨⟨(R u71 Z729 71),Z4026,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,Z2229,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3210 u122 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1027 u5 5),Z4162,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1760,Z2368⟩,⟨⟨Z454,Z3668,Z454,Z454⟩,(R u57 Z1225 57),(R u70 Z1941 70),(R u57 Z2499 57)⟩,⟨⟨Z592,Z3962,Z592,Z592⟩,Z1395,Z2121,Z2730⟩,⟨⟨(R u1 Z795 1),(R Z4046 u84 84),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 Z1550 63),Z2259,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3321,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1060 6),(R u100 Z1830 100),(R u63 Z2394 63)⟩,⟨⟨Z484,Z3902,Z484,Z484⟩,Z1263,(R u71 Z1991 71),(R u50 Z2554 50)⟩,⟨⟨(R Z632 u69 69),(R Z3982 u84 84),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1445,Z2158,Z2757⟩,⟨⟨Z845,Z4069,Z845,Z845⟩,(R u96 Z1620 96),(R (R Z2299 u61 61) u173 173),Z2901⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),Z35,Z35⟩,⟨Z913,Z4119,Z913,Z913⟩,(R u1 Z1644 1),Z2331⟩,⟨⟨(R u1 Z373 1),Z3445,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1113 7),(R Z1874 u5 5),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z527,Z3928,Z527,Z527⟩,(R Z1318 u122 122),Z2045,(R Z2642 u123 123)⟩,⟨⟨(R u7 Z688 7),Z4009,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1486,Z2203,(R Z2802 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z963,Z4141,Z963,Z963⟩,Z1693,Z2354⟩,⟨⟨Z424,Z3613,Z424,Z424⟩,Z1163,(R u6 Z1912 6),Z2477⟩,⟨⟨Z563,(R Z3946 u84 84),Z563,Z563⟩,(R Z1373 u123 123),(R u121 Z2093 121),(R u100 Z2679 100)⟩,⟨⟨Z739,Z4030,Z739,Z739⟩,Z1517,Z2236,Z2836⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3304,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1035,(R u100 Z1773 100),Z2374⟩,⟨⟨Z463,Z3696,Z463,Z463⟩,(R u57 Z1232 57),(R u70 Z1949 70),(R u57 Z2506 57)⟩,⟨⟨(R Z602 u5 5),Z3968,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1404,Z2128,Z2739⟩,⟨⟨(R u1 Z811 1),Z4053,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1563 96),(R u100 Z2263 100),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3372,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1074 6),(R u100 Z1839 100),Z2410⟩,⟨⟨Z495,(R Z3906 u84 84),Z495,Z495⟩,Z1274,(R u71 Z1999 71),(R (R (R u50 Z2565 50) u58 58) u178 178)⟩,⟨⟨(R u6 Z642 6),Z3986,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1454 u61 61) u157 157),(R Z2166 u122 122),(R u50 Z2764 50)⟩,⟨⟨Z856,Z4074,Z856,Z856⟩,(R u96 Z1624 96),Z2303,Z2906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z894 u84 84) u114 114),Z4082,(R (R Z894 u84 84) u114 114),(R (R Z894 u84 84) u114 114)⟩,(R u96 Z1629 96),Z2311⟩,⟨⟨Z315,Z3380,Z315,Z315⟩,(R u70 Z1089 70),(R u100 Z1847 100),Z2421⟩,⟨⟨Z507,Z3911,Z507,Z507⟩,(R (R Z1292 u58 58) u154 154),Z2005,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u70 Z661 70),Z3996,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1462,Z2177,(R u50 Z2770 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3095,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z937,Z4126,Z937,Z937⟩,(R u1 Z1655 1),Z2336⟩,⟨⟨(R u65 Z396 65),Z3498,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),Z1883,Z2464⟩,⟨⟨Z538,Z3933,Z538,Z538⟩,(R (R Z1344 u59 59) u155 155),Z2061,(R u50 Z2648 50)⟩,⟨⟨(R u71 Z714 71),Z4016,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1499,(R Z2220 u123 123),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3198,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z977 u148 148),Z4153,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u100 Z1720 100),Z2360⟩,⟨⟨Z437,Z3642,Z437,Z437⟩,Z1193,(R u6 Z1921 6),Z2486⟩,⟨⟨Z575,Z3951,Z575,Z575⟩,Z1379,(R u121 Z2104 121),Z2706⟩,⟨⟨Z772,(R Z4038 u84 84),Z772,Z772⟩,(R u96 Z1523 96),Z2252,(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u96 Z3309 96),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1045,(R u100 Z1780 100),Z2382⟩,⟨⟨Z472,Z3854,Z472,Z472⟩,(R u121 Z1251 121),(R u7 Z1962 7),(R u121 Z2532 121)⟩,⟨⟨Z616,Z3973,Z616,Z616⟩,(R u96 Z1413 96),(R (R Z2140 u58 58) u170 170),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z828 65),Z4059,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1586 u127 127),Z2268,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z4087,Z898,Z898⟩,(R u96 Z1634 96),(R Z2323 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3412,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1097 70),(R u100 Z1851 100),(R Z2433 u127 127)⟩,⟨⟨Z516,Z3919,Z516,Z516⟩,Z1296,(R Z2033 u36 36),Z2623⟩,⟨⟨(R u70 Z670 70),Z4000,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1471,(R Z2192 u171 171),Z2783⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z947 u84 84),Z4130,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u65 Z1670 65),Z2341⟩,⟨⟨(R u65 Z405 65),Z3522,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1148 71),Z1890,Z2468⟩,⟨⟨(R Z553 u140 140),Z3939,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1354,(R u57 Z2072 57),Z2654⟩,⟨⟨(R u71 Z723 71),Z4022,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1509 96),Z2224,(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3206 u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,Z4158,Z1013,Z1013⟩,(R Z1744 u114 114),Z2365⟩,⟨⟨Z448,Z3661,Z448,Z448⟩,Z1216,(R u70 Z1935 70),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z579,Z3959,Z579,Z579⟩,Z1389,Z2112,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u96 Z784 96),(R Z4043 u84 84),(R u96 Z784 96),(R u96 Z784 96)⟩,Z1534,Z2256,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3318,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1054 u69 69),Z1789,(R u63 Z2388 63)⟩,⟨⟨Z478,Z3897,Z478,Z478⟩,(R u121 Z1258 121),(R u7 Z1977 7),(R u50 Z2547 50)⟩,⟨⟨Z625,Z3979,Z625,Z625⟩,Z1428,Z2150,(R u50 Z2754 50)⟩,⟨⟨(R u65 Z835 65),Z4066,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1617 96),Z2281,Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z903,Z4115,Z903,Z903⟩,(R u96 Z1638 96),(R Z2328 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3424,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1103 70),Z1864,Z2439⟩,⟨⟨Z524,Z3923,Z524,Z524⟩,Z1307,Z2040,Z2632⟩,⟨⟨(R u70 Z677 70),Z4006,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1479 u125 125),(R (R Z2196 u59 59) u171 171),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3104 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z956,Z4136,Z956,Z956⟩,(R u65 Z1679 65),Z2346⟩,⟨⟨(R u65 Z412 65),Z3582,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1155 71),(R Z1901 u69 69),Z2473⟩,⟨⟨Z558,Z3943,Z558,Z558⟩,(R Z1370 u123 123),(R u57 Z2080 57),(R u50 Z2662 50)⟩,⟨⟨(R u71 Z730 71),Z4027,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1513,Z2230,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3301,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1028 u5 5),Z4163,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1763,Z2369⟩,⟨⟨Z457,Z3670,Z457,Z457⟩,(R u57 Z1226 57),(R u70 Z1944 70),(R u57 Z2502 57)⟩,⟨⟨Z596,Z3963,Z596,Z596⟩,(R Z1398 u32 32),Z2122,Z2733⟩,⟨⟨(R u1 Z798 1),Z4048,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u63 Z1553 63),(R u100 Z2260 100),(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3323,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1063 6),(R u100 Z1833 100),(R u63 Z2399 63)⟩,⟨⟨Z487,Z3903,Z487,Z487⟩,Z1269,(R u71 Z1993 71),(R u50 Z2560 50)⟩,⟨⟨(R u6 Z635 6),Z3983,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1450 u61 61) u157 157),Z2161,(R u50 Z2758 50)⟩,⟨⟨Z847,Z4071,Z847,Z847⟩,(R u96 Z1621 96),(R (R Z2300 u61 61) u173 173),Z2902⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z916,Z4120,Z916,Z916⟩,(R u1 Z1647 1),Z2332⟩,⟨⟨(R u1 Z376 1),Z3446,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1116 7),(R Z1875 u5 5),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z528,Z3929,Z528,Z528⟩,(R Z1319 u122 122),(R u100 Z2048 100),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z691 7),Z4010,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1487,Z2209,(R Z2804 u114 114)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z972 u148 148),Z4142,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1698,Z2356⟩,⟨⟨Z425,Z3632,Z425,Z425⟩,Z1170,(R u6 Z1914 6),Z2482⟩,⟨⟨Z564,Z3947,Z564,Z564⟩,(R Z1374 u123 123),(R u121 Z2096 121),(R u100 Z2681 100)⟩,⟨⟨Z746,(R Z4032 u84 84),Z746,Z746⟩,(R u96 Z1518 96),Z2239,Z2838⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u96 Z3305 96),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1037,(R u100 Z1774 100),Z2377⟩,⟨⟨Z466,Z3746,Z466,Z466⟩,(R u57 Z1234 57),(R u70 Z1950 70),(R u121 Z2525 121)⟩,⟨⟨Z607,Z3969,Z607,Z607⟩,Z1405,Z2130,Z2742⟩,⟨⟨(R Z814 u145 145),Z4054,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1565 96),(R u100 Z2264 100),Z2886⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3373,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1076 6),(R u100 Z1841 100),Z2412⟩,⟨⟨Z496,Z3907,Z496,Z496⟩,Z1275,(R u71 Z2000 71),(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨(R u6 Z644 6),Z3988,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1456,(R Z2167 u122 122),(R u50 Z2765 50)⟩,⟨⟨(R u50 Z858 50),Z4075,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u96 Z1625 96),Z2304,Z2907⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473645 ok2473645)
