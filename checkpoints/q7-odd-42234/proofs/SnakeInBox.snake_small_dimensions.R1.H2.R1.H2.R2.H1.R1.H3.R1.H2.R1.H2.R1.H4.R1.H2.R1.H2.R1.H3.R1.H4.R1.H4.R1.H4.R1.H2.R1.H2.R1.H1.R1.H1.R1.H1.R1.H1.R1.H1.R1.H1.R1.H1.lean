import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2437587 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131407411994799) (lf 286739) (lf 286739)) (node (lf 1035927981531660455) (lf 105565599039546) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 96114251527134608856825886) (lf 51133398278171)) (node (node (lf 99516339658901) (lf 69826371108926) (lf 99516339658901) (lf 99516339658901)) (node (lf 11611234469) (lf 131956697071716) (lf 11611234469) (lf 11611234469)) (lf 55531042021443) (lf 123710025179297)) (node (node (lf 1286173) (lf 3195163) (lf 1286173) (lf 1286173)) (lf 3959840787) (lf 8560262142083443753096) (lf 128108608643239)) (node (node (lf 2617548835) (lf 3162479) (lf 2617548835) (lf 2617548835)) (lf 106115288719513) (lf 12396644407632502292552) (lf 130307900334251))) (node (node (node (lf 13423149193) (lf 62129386946608) (lf 13423149193) (lf 13423149193)) (node (lf 128104984289447) (lf 123158187999296) (lf 128104984289447) (lf 128104984289447)) (lf 140200551833775) (lf 53332555816989)) (node (node (lf 86871620378770) (lf 141304359002353) (lf 86871620378770) (lf 86871620378770)) (lf 7449600047) (lf 125908377247941) (lf 6778806339)) (node (node (lf 2214846491) (lf 3244331) (lf 2214846491) (lf 2214846491)) (lf 12349513892) (lf 129207314768067) (lf 9076870067985174806694)) (node (node (lf 55528088969251) (lf 125354526933016) (lf 55528088969251) (lf 55528088969251)) (lf 32439015923739) (lf 1080987069898670280) (lf 130307900350669))) (node (node (node (lf 1204243) (lf 132506789224625) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123400) (lf 139651399532616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389105) (lf 53332690034767)) (node (node (lf 119309428007063) (lf 3187075) (lf 119309428007063) (lf 119309428007063)) (lf 62126769446959) (lf 113263121064130) (lf 15772442787)) (node (node (lf 14966579355) (lf 3277117) (lf 14966579355) (lf 14966579355)) (lf 105015642742935) (lf 15906513101) (lf 7047258153)) (node (node (lf 125905692598437) (lf 126455112319016) (lf 125905692598437) (lf 125905692598437)) (lf 33539064504365) (lf 396363501956268052) (lf 9298240007367613317292))) (node (node (node (lf 29139004465171) (lf 139654554501302) (lf 29139004465171) (lf 29139004465171)) (node (lf 129205167055019) (lf 2064508) (lf 129205167055019) (lf 129205167055019)) (lf 6644342851) (lf 1008928926708908190)) (node (node (lf 50031738707987) (lf 3293453) (lf 50031738707987) (lf 50031738707987)) (lf 132503030833321) (lf 110514274869385) (lf 128108474179749)) (node (node (lf 10625756967207516225564) (lf 3195211) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 3825655833) (lf 16040730831) (lf 132506789159081)) (node (node (lf 10846928735012546469922) (lf 131953475846196) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 35738356244527) (lf 6510288969) (lf 69826438291535)))) (node (node (node (node (lf 1335443) (lf 140203773452463) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 119859250413626) (lf 26940786663433) (lf 26940786663433)) (lf 106115691405471) (lf 423388948615217178)) (node (node (lf 810733705035423890) (lf 141304358887647) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 15906218149) (lf 131956831289446) (lf 15906218149) (lf 15906218149)) (lf 55531042086981) (lf 141302345441489)) (node (node (lf 6241361947) (lf 3211553) (lf 6241361947) (lf 6241361947)) (lf 33538661834789) (lf 58829979607107) (lf 135805324288167)) (node (node (lf 2886000675) (lf 3252619) (lf 2886000675) (lf 2886000675)) (lf 101716973658265) (lf 123709085573325) (lf 131407411765419))) (node (node (node (lf 1417373) (lf 141303419363561) (lf 1417373) (lf 1417373)) (node (lf 101716705222821) (lf 131954281152576) (lf 101716705222821) (lf 101716705222821)) (lf 9371810785588751548574) (lf 68725718605901)) (node (node (lf 1253401) (lf 141304358904001) (lf 1253401) (lf 1253401)) (lf 12819243183) (lf 1026937276964839618) (lf 6913024035)) (node (node (lf 2080595991) (lf 3211569) (lf 2080595991) (lf 2080595991)) (lf 101167217803412) (lf 1053962173398212802) (lf 57731273498697)) (node (node (lf 55528894308389) (lf 138548666662936) (lf 55528894308389) (lf 55528894308389)) (lf 270248416591036442) (lf 5704933395) (lf 139104396091621))) (node (node (node (lf 5570207763) (lf 9445818464107209818288) (lf 5570207763) (lf 5570207763)) (node (lf 58827831894059) (lf 125358553464916) (lf 58827831894059) (lf 58827831894059)) (lf 141300197744817) (lf 69825498701855)) (node (node (lf 119307280490633) (lf 3260675) (lf 119307280490633) (lf 119307280490633)) (lf 62126769446953) (lf 1646665) (lf 57181383442500)) (node (node (lf 8191210140627843104918) (lf 3309887) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1107989974287310998) (lf 5436465227) (lf 62129453998121)) (node (node (lf 1026915284316102818) (lf 139649252048936) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 68723570860061) (lf 14497259716) (lf 62129856929871))) (node (node (node (lf 46731190542357) (lf 8389361724) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944579064430763) (lf 126458467762266) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 1843297)) (node (node (lf 102815008792731) (lf 3244303) (lf 102815008792731) (lf 102815008792731)) (lf 1080961229026328744) (lf 119311039013061) (lf 1044961022799544484)) (node (node (lf 106113677910169) (lf 3211601) (lf 106113677910169) (lf 106113677910169)) (lf 31339638497305) (lf 14966972615) (lf 1080992019110232232)) (node (node (lf 100616656707747) (lf 105565330604086) (lf 100616656707747) (lf 100616656707747)) (lf 35738356211743) (lf 123709622493385) (lf 110621361574202983892762670)))) (node (node (node (node (lf 1122313) (lf 9372026984762365821102) (lf 1122313) (lf 1122313)) (node (lf 3837174991453258285064) (lf 128655343566906) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 140200686117047) (lf 14899962058)) (node (node (lf 30238247673875) (lf 140204310388927) (lf 30238247673875) (lf 30238247673875)) (node (lf 3288719399) (lf 138554169589866) (lf 3288719399) (lf 3288719399)) (lf 117111478853827) (lf 1013431976446263456)) (node (node (lf 4093878293) (lf 3227941) (lf 4093878293) (lf 4093878293)) (lf 33538930286613) (lf 120410416455883) (lf 135805726941383)) (node (node (lf 11476967587) (lf 98966247473176) (lf 11476967587) (lf 11476967587)) (lf 833265998702641304) (lf 132506252353743) (lf 1071986469458493610))) (node (node (node (lf 385055) (lf 141303419347177) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 1638472) (lf 128105521160357) (lf 128105521160357)) (lf 1581121) (lf 53332555767837)) (node (node (lf 3246879176145877778440) (lf 141304224555201) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 16040452267) (lf 56630151028807) (lf 15504023779)) (node (node (lf 6375596055) (lf 3195187) (lf 6375596055) (lf 6375596055)) (lf 279253966913945638) (lf 6241755211) (lf 62129454243881)) (node (node (lf 10773348927599370608674) (lf 102265856147496) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 12752216218) (lf 1744981) (lf 139104396091565))) (node (node (node (lf 3025491222364862709779) (lf 811059) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 10994736881380318609451) (lf 138552693194836) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1153027620231119008) (lf 123710025195727)) (node (node (lf 7969714099905612644488) (lf 3211529) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11216124835161333661736) (lf 44535120437257) (lf 57181383196708)) (node (node (lf 53328528793625) (lf 3227973) (lf 53328528793625) (lf 53328528793625)) (lf 35737953558581) (lf 6375989323) (lf 128108608659657)) (node (node (lf 30239321546787) (lf 109963242962996) (lf 30239321546787) (lf 30239321546787)) (lf 68723839311917) (lf 14295793812) (lf 62129856897071))) (node (node (node (lf 10182981046451145187346) (lf 2097405) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 3288703019) (lf 125359358771296) (lf 3288703019) (lf 3288703019)) (lf 15235342531) (lf 53332689952801)) (node (node (lf 120409073885339) (lf 3178773) (lf 120409073885339) (lf 120409073885339)) (lf 3691421747) (lf 119310502109321) (lf 56631493189671)) (node (node (lf 123705863938201) (lf 3195229) (lf 123705863938201) (lf 123705863938201)) (lf 4362543145) (lf 1712209) (lf 60480320979018)) (node (node (lf 127005875314855) (lf 119858981978166) (lf 127005875314855) (lf 127005875314855)) (lf 34638576148527) (lf 123159866671304) (lf 132507192090799)))) (node (node (node (node (lf 145140367032329) (lf 62129789796432) (lf 145140367032329) (lf 145140367032329)) (node (lf 101716168335525) (lf 109964048269376) (lf 101716168335525) (lf 101716168335525)) (lf 105015911309471) (lf 122060489179290)) (node (node (lf 87421443301523) (lf 1153061708850118846) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243499) (lf 139654889193596) (lf 4228243499) (lf 4228243499)) (lf 125908377182403) (lf 1153045214162190496)) (node (node (lf 10537361557) (lf 3227943) (lf 10537361557) (lf 10537361557)) (lf 252230719546621972) (lf 129207314784459) (lf 9076870068535266394278)) (node (node (lf 15235113123) (lf 109961363914776) (lf 15235113123) (lf 15235113123)) (lf 34638710399027) (lf 132506252353737) (lf 139104396091627))) (node (node (node (lf 1433759) (lf 141303419347121) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 126457259802696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 292768064666533936) (lf 68725718556701)) (node (node (lf 101715631349911) (lf 1157564759124213952) (lf 101715631349911) (lf 101715631349911)) (lf 8781505959783715651750) (lf 113812943986883) (lf 15772475619)) (node (node (lf 12819112095) (lf 3309881) (lf 12819112095) (lf 12819112095)) (lf 105015777091751) (lf 14027432139) (lf 7584161893)) (node (node (lf 99517413499043) (lf 1376296) (lf 99517413499043) (lf 99517413499043)) (lf 35738222026805) (lf 51133264076869) (lf 9298240007368016167084))) (node (node (node (lf 84672462880915) (lf 2015458) (lf 84672462880915) (lf 84672462880915)) (node (lf 129204227498147) (lf 1867876) (lf 129204227498147) (lf 129204227498147)) (lf 1597507) (lf 140202833862815)) (node (node (lf 7969822190145161560200) (lf 3178765) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106114751783081) (lf 3837319128084159954952) (lf 130307497681093)) (node (node (lf 53330676293661) (lf 3211591) (lf 53330676293661) (lf 53330676293661)) (lf 35737953558553) (lf 7449862223) (lf 128108608430249)) (node (node (lf 56628540153895) (lf 123157382692916) (lf 56628540153895) (lf 56628540153895)) (lf 95507501207548606221221916) (lf 6510288981) (lf 61030076833871))) (node (node (node (lf 117108257235091) (lf 69826438225983) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094042157) (lf 138553498501216) (lf 4094042157) (lf 4094042157)) (lf 46734143692867) (lf 436900846807679008)) (node (node (lf 120409073868947) (lf 3211543) (lf 120409073868947) (lf 120409073868947)) (lf 3959873587) (lf 7969930299079227113608) (lf 468430992672604198)) (node (node (lf 1008894837821505688) (lf 3318163) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115288719541) (lf 53331750395977) (lf 495454789460115498)) (node (node (lf 127005875364007) (lf 128655075131446) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705567) (lf 1794139) (lf 140203907735759))))) (node (node (node (node (node (lf 548883) (lf 140203773485263) (lf 548883) (lf 548883)) (node (lf 1035927981531652258) (lf 109963645616186) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 96114251522628260181950494) (lf 52232909905995)) (node (node (lf 117108525703317) (lf 141304358953199) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218155) (lf 138553766936676) (lf 15906218155) (lf 15906218155)) (lf 46734412161093) (lf 141302345490641)) (node (node (lf 2214830107) (lf 3244315) (lf 2214830107) (lf 2214830107)) (lf 92484965266054652776169490) (lf 1663051) (lf 135805726957799)) (node (node (lf 2885984291) (lf 3285391) (lf 2885984291) (lf 2885984291)) (lf 101717107875993) (lf 12396716465226540220488) (lf 130307900137643))) (node (node (node (lf 368669) (lf 132507192107241) (lf 368669) (lf 368669)) (node (lf 101716168335497) (lf 125357211287616) (lf 101716168335497) (lf 101716168335497)) (lf 140200551833759) (lf 51133398294605)) (node (node (lf 100065759912082) (lf 141304359002337) (lf 100065759912082) (lf 100065759912082)) (lf 4058562945784431853606) (lf 954875284611965122) (lf 6778806307)) (node (node (lf 2214846487) (lf 3260715) (lf 2214846487) (lf 2214846487)) (lf 12349513876) (lf 981897982156300482) (lf 1908841)) (node (node (lf 55528894275619) (lf 126454038577176) (lf 55528894275619) (lf 55528894275619)) (lf 279256166205636650) (lf 1080987069898653896) (lf 130307900350637))) (node (node (node (lf 1543675923) (lf 9445818464107210014928) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034107016) (lf 1736788) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389089) (lf 69825498701915)) (node (node (lf 88520954912905) (lf 3195139) (lf 88520954912905) (lf 88520954912905)) (lf 35737416605737) (lf 126457260597442) (lf 8634112179769926238370)) (node (node (lf 12819095703) (lf 3309885) (lf 12819095703) (lf 12819095703)) (lf 135802505322663) (lf 15906480325) (lf 57731139051561)) (node (node (lf 125906229469349) (lf 128654135607336) (lf 125906229469349) (lf 125906229469349)) (lf 33539064504349) (lf 414377900465750036) (lf 1957999))) (node (node (node (lf 46731190509587) (lf 2072701) (lf 46731190509587) (lf 46731190509587)) (node (lf 129205167022243) (lf 2080894) (lf 129205167022243) (lf 129205167022243)) (lf 5033746499) (lf 1144037465621479582)) (node (node (lf 10404224882845128286226) (lf 3326221) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 132504104607917) (lf 119311039013063) (lf 130307497435301)) (node (node (lf 88521357631641) (lf 3244363) (lf 88521357631641) (lf 88521357631641)) (lf 35737953542185) (lf 13893198023) (lf 1080992019110461640)) (node (node (lf 10847144907794660253730) (lf 138550545711156) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 35738356244511) (lf 53332287234073) (lf 69826438291503)))) (node (node (node (node (lf 1597587) (lf 9372026984762366017742) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 123157785346106) (lf 31339370061861) (lf 31339370061861)) (lf 140200686117051) (lf 414381199000682522)) (node (node (lf 954848893111279762) (lf 141304358887615) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1062946280693907620) (lf 138553901154406) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 11953868503918762827842) (lf 123709622460577)) (node (node (lf 2214830101) (lf 3277089) (lf 2214830101) (lf 2214830101)) (lf 33538661834773) (lf 12175256455500821782594) (lf 128108608413863)) (node (node (lf 3422871587) (lf 3187075) (lf 3422871587) (lf 3422871587)) (lf 106115288604825) (lf 132505178595533) (lf 129207851638955))) (node (node (node (lf 1679517) (lf 132507192074449) (lf 1679517) (lf 1679517)) (node (lf 97318121808009) (lf 138551351017536) (lf 97318121808009) (lf 97318121808009)) (lf 9371810785588751483038) (lf 68725718605853)) (node (node (lf 18143619768341) (lf 141304358772929) (lf 18143619768341) (lf 18143619768341)) (lf 16040468655) (lf 1026937276964864197) (lf 7181459523)) (node (node (lf 4228112411) (lf 3244337) (lf 4228112411) (lf 4228112411)) (lf 1499191) (lf 1679437) (lf 57731273498665)) (node (node (lf 55528894341157) (lf 139648178307096) (lf 55528894341157) (lf 55528894341157)) (lf 279255615845777434) (lf 6107586627) (lf 132507057823949))) (node (node (node (lf 1812127763) (lf 9445818464106941382832) (lf 1812127763) (lf 1812127763)) (node (lf 58827831861283) (lf 126458065109076) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744801) (lf 69825364451407)) (node (node (lf 119309428007061) (lf 3326211) (lf 119309428007061) (lf 119309428007061)) (lf 11215908654132681343016) (lf 44535120453701) (lf 57181383442468)) (node (node (lf 1318945) (lf 3350935) (lf 1318945) (lf 1318945)) (lf 1107986675685179542) (lf 5436465223) (lf 7047028777)) (node (node (lf 1026919682362613922) (lf 100067638165556) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 35738221977645) (lf 118761551593620) (lf 62129856929839))) (node (node (node (lf 46732801155093) (lf 8389361724) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053944578930204834) (lf 131956025983066) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624713411) (lf 53332690051153)) (node (node (lf 120407194837147) (lf 3260687) (lf 120407194837147) (lf 120407194837147)) (lf 1080969475564880044) (lf 128107132035269) (lf 1062975421309026468)) (node (node (lf 123705863954585) (lf 3244369) (lf 123705863954585) (lf 123705863954585)) (lf 3825639465) (lf 16040714439) (lf 1080992018976014504)) (node (node (lf 127004935774371) (lf 109963377180726) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956087) (lf 123709622493337) (lf 132507192090855)))) (node (node (node (node (lf 40134926082057) (lf 9372026984762097385646) (lf 40134926082057) (lf 40134926082057)) (node (lf 3837174995301750325256) (lf 131953878499386) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200686117039) (lf 14899962010)) (node (node (lf 30238650343447) (lf 140204310257855) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228259887) (lf 139653681234026) (lf 4228259887) (lf 4228259887)) (lf 125907571876035) (lf 1153045214564909216)) (node (node (lf 6241361941) (lf 3309861) (lf 6241361941) (lf 6241361941)) (lf 33538661720085) (lf 129206509478091) (lf 131407143297191)) (node (node (lf 15235063971) (lf 100065759117336) (lf 15235063971) (lf 15235063971)) (lf 864792845495894168) (lf 123709085556937) (lf 1062978719843958954))) (node (node (node (lf 647199) (lf 132507057856721) (lf 647199) (lf 647199)) (node (lf 128105521225897) (lf 119860189937736) (lf 128105521225897) (lf 128105521225897)) (lf 35738356260897) (lf 68725987057741)) (node (node (lf 3246879176145877762056) (lf 141303419248833) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 12819226791) (lf 1468216364308684866) (lf 15772459235)) (node (node (lf 6375858207) (lf 3227955) (lf 6375858207) (lf 6375858207)) (lf 279253966913945622) (lf 5436448837) (lf 7047274569)) (node (node (lf 95119098552483) (lf 105564391079976) (lf 95119098552483) (lf 95119098552483)) (lf 104466155389082) (lf 51132995625029) (lf 139104127590605))) (node (node (node (lf 10134659219) (lf 679987) (lf 10134659219) (lf 10134659219)) (node (lf 102816082665643) (lf 139652204838996) (lf 102816082665643) (lf 102816082665643)) (lf 1153027620231053472) (lf 140202833862875)) (node (node (lf 7969822190145161576596) (lf 3227913) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 97318524526761) (lf 3837319128084159971396) (lf 130307766132963)) (node (node (lf 53330676293663) (lf 3293509) (lf 53330676293663) (lf 53330676293663)) (lf 31339772813337) (lf 7449731147) (lf 128108608659625)) (node (node (lf 56627600613411) (lf 116560312827956) (lf 56627600613411) (lf 56627600613411)) (lf 68723839311901) (lf 118761551593620) (lf 69826572574799))) (node (node (node (lf 10182981059645553156114) (lf 17181941996) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 3020251173) (lf 126458870415456) (lf 3020251173) (lf 3020251173)) (lf 15235375299) (lf 436900847076180048)) (node (node (lf 102815008776339) (lf 3195157) (lf 102815008776339) (lf 102815008776339)) (lf 3959857203) (lf 128106595131529) (lf 61029808136231)) (node (node (lf 123708011454621) (lf 3277149) (lf 123708011454621) (lf 123708011454621)) (lf 4362543129) (lf 53331750412361) (lf 60480320978986)) (node (node (lf 100617059360931) (lf 123157516910646) (lf 100617059360931) (lf 100617059360931)) (lf 34638576148511) (lf 123159866671256) (lf 140203907735783)))) (node (node (node (node (lf 110512261243017) (lf 62129789796400) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 116561118134336) (lf 92919941079177) (lf 92919941079177)) (lf 140200551866551) (lf 53332555817045)) (node (node (lf 100615582834835) (lf 1153061708849987774) (lf 100615582834835) (lf 100615582834835)) (lf 7449468971) (lf 117111747322053) (lf 1859683)) (node (node (lf 10805813397) (lf 3309863) (lf 10805813397) (lf 10805813397)) (lf 270245118056103956) (lf 120410416439491) (lf 8781695141208057757862)) (node (node (lf 1017906985415508131) (lf 116558433779736) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 34638710399019) (lf 1008921229322191048) (lf 132507057873101))) (node (node (node (lf 1695903) (lf 132507057660081) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 128656283091016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 292768064666533920) (lf 105180088500219139439820828)) (node (node (lf 119307817394327) (lf 1157564758318907584) (lf 119307817394327) (lf 119307817394327)) (lf 1450033) (lf 127007083520195) (lf 15504007363)) (node (node (lf 14966595743) (lf 3178813) (lf 14966595743) (lf 14966595743)) (lf 105015777091735) (lf 13758980293) (lf 62129454227529)) (node (node (lf 125905692565667) (lf 119858042454056) (lf 125905692565667) (lf 125905692565667)) (lf 35738222026797) (lf 51132995510293) (lf 8855504637150434525356))) (node (node (node (lf 1220629) (lf 17114783975) (lf 1220629) (lf 1220629)) (node (lf 129205167038635) (lf 1884262) (lf 129205167038635) (lf 129205167038635)) (lf 4765294659) (lf 140202699612367)) (node (node (lf 1269787) (lf 3195149) (lf 1269787) (lf 1269787)) (lf 132503030849705) (lf 114912455614661) (lf 125909316706469)) (node (node (lf 53330676293657) (lf 3227975) (lf 53330676293657) (lf 53330676293657)) (lf 4362543159) (lf 14027448523) (lf 132506789388489)) (node (node (lf 56628003266595) (lf 125356405981236) (lf 56628003266595) (lf 56628003266595)) (lf 95509714830349899919622172) (lf 53332287332377) (lf 61030076833839))) (node (node (node (lf 99516339626131) (lf 8523726942) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009381) (lf 139653010145376) (lf 4094009381) (lf 4094009381)) (lf 55530236715075) (lf 436899747296051232)) (node (node (lf 837756402579759250) (lf 3227927) (lf 837756402579759250) (lf 837756402579759250)) (lf 3691405347) (lf 8560226109437932765320) (lf 495453140528185382)) (node (node (lf 1008911880453079196) (lf 3342687) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 101717107974313) (lf 62127843418185) (lf 131407546245323)) (node (node (lf 819750800968704162) (lf 131953610063926) (lf 819750800968704162) (lf 819750800968704162)) (lf 69823216672815) (lf 52233044189267) (lf 140203907735727))))) (node (node (node (node (node (lf 548899) (lf 140203773485231) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 116560715481146) (lf 1384489) (lf 1384489)) (lf 106115691405495) (lf 423388948615282762)) (node (node (lf 117110136316053) (lf 141304358953183) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686309) (lf 139653278580836) (lf 11879686309) (lf 11879686309)) (lf 55530505183301) (lf 123710025113761)) (node (node (lf 1946378261) (lf 3277083) (lf 1946378261) (lf 1946378261)) (lf 1482805) (lf 58829979623499) (lf 131407277777063)) (node (node (lf 3422855203) (lf 3309935) (lf 3422855203) (lf 3422855203)) (lf 106115288703145) (lf 12396716473473078771788) (lf 131407411962059))) (node (node (node (lf 630829) (lf 141303419363565) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 126456722931776) (lf 128105521160359) (lf 128105521160359)) (lf 7084410014100092207262) (lf 68725718605909)) (node (node (lf 100066162573463) (lf 141304359002305) (lf 100066162573463) (lf 100066162573463)) (lf 11879702699) (lf 1026932878649893058) (lf 7181492323)) (node (node (lf 4228128799) (lf 3309867) (lf 4228128799) (lf 4228128799)) (lf 101167217803412) (lf 1053955576194228418) (lf 62129454243941)) (node (node (lf 29140078370853) (lf 128653061865496) (lf 29140078370853) (lf 29140078370853)) (lf 279256166205636634) (lf 6107603027) (lf 139104127639757))) (node (node (node (lf 1812111379) (lf 9445818464107210014896) (lf 1812111379) (lf 1812111379)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (lf 141300197744825) (lf 53332690034719)) (node (node (lf 101715631349909) (lf 3219847) (lf 101715631349909) (lf 101715631349909)) (lf 62125695672361) (lf 126457663258823) (lf 1876069)) (node (node (lf 14966579351) (lf 3211583) (lf 14966579351) (lf 14966579351)) (lf 855785096552431766) (lf 1062963875027697860) (lf 7584161865)) (node (node (lf 125906229502117) (lf 131952670539816) (lf 125906229502117) (lf 125906229502117)) (lf 68723570860085) (lf 414379549934518292) (lf 62129856929895))) (node (node (node (lf 46732801122323) (lf 1024092) (lf 46732801122323) (lf 46732801122323)) (node (lf 837765199746654370) (lf 123159932829786) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570617411) (lf 1144037465621381278)) (node (node (lf 10404368998033204142098) (lf 3162383) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 132504104607913) (lf 114912455614601) (lf 1062977070778040516)) (node (node (lf 106113677910173) (lf 3342667) (lf 106113677910173) (lf 106113677910173)) (lf 35737953542169) (lf 14966972619) (lf 1080992019110461608)) (node (node (lf 10847144912193109418018) (lf 139650057355316) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 69823350956091) (lf 6510288921) (lf 110620845065368920025317422)))) (node (node (node (node (lf 1597603) (lf 9372026984762366017710) (lf 1597603) (lf 1597603)) (node (lf 2066251531580122365960) (lf 125356808634426) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115691372719) (lf 423388398255423514)) (node (node (lf 954862087519248530) (lf 141304358756543) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1433647) (lf 139653412798566) (lf 1433647) (lf 1433647)) (lf 11953940561512800755778) (lf 141302345441441)) (node (node (lf 4093911069) (lf 3178789) (lf 4093911069) (lf 4093911069)) (lf 29140480991253) (lf 12175328513094859710530) (lf 131407143526599)) (node (node (lf 3615787041520735256611) (lf 3219847) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 864792845495992488) (lf 123709085573321) (lf 1071986469458690250))) (node (node (node (lf 1679533) (lf 132507192074417) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 139650862661696) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588483047582) (lf 53332555767885)) (node (node (lf 3246879176145877778452) (lf 141304224686305) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 11745452199) (lf 1630279) (lf 7181459491)) (node (node (lf 6375596059) (lf 3309873) (lf 6375596059) (lf 6375596059)) (lf 34638307680295) (lf 5436448843) (lf 7584161895)) (node (node (lf 10773132750418941878306) (lf 98967321215016) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 105015911211163) (lf 6107586579) (lf 132507057823917))) (node (node (node (lf 3422740499) (lf 9445818463007429755056) (lf 3422740499) (lf 3422740499)) (node (lf 10994520702001000833058) (lf 128657088397396) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 869299194036617376) (lf 69825364451359)) (node (node (lf 119309428072601) (lf 3350935) (lf 119309428072601) (lf 119309428072601)) (lf 11216124826914795126824) (lf 48933703852103) (lf 468429893160960036)) (node (node (lf 35736342749213) (lf 3178821) (lf 35736342749213) (lf 35736342749213)) (lf 1107989974220062870) (lf 6376005711) (lf 108807456308923179341512744)) (node (node (lf 1026919682631049378) (lf 102266661453876) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738221977629) (lf 14497259668) (lf 69826572574823))) (node (node (node (lf 46732801187861) (lf 17181941996) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944579064422562) (lf 138553095848026) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15235326147) (lf 53332690051105)) (node (node (lf 102814874558611) (lf 3293455) (lf 102814874558611) (lf 102814874558611)) (lf 1080969475564880040) (lf 114912455598217) (lf 1062977070777794724)) (node (node (lf 123708011454623) (lf 3342673) (lf 123708011454623) (lf 123708011454623)) (lf 3825639449) (lf 16040845519) (lf 1925227)) (node (node (lf 100617059377319) (lf 116560447045686) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956079) (lf 119311307448473) (lf 140203907735787)))) (node (node (node (node (lf 145138219417609) (lf 9372022478413690945710) (lf 145138219417609) (lf 145138219417609)) (node (lf 3837174995301750308872) (lf 138550948364346) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 140200686117023) (lf 122060489179290)) (node (node (lf 1252017190694215698) (lf 140203773386943) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 7449485359) (lf 138554572243056) (lf 7449485359) (lf 7449485359)) (lf 117111747289283) (lf 1153045214564843680)) (node (node (lf 6241624093) (lf 3326245) (lf 6241624093) (lf 6241624093)) (lf 270246767524986916) (lf 120410282221763) (lf 135805189808295)) (node (node (lf 11476983971) (lf 102264782405656) (lf 11476983971) (lf 11476983971)) (lf 864792845361676440) (lf 132505178579145) (lf 1071985919098699946))) (node (node (node (lf 647215) (lf 132507057856689) (lf 647215) (lf 647215)) (node (lf 128104984289417) (lf 123158724870216) (lf 128104984289417) (lf 128104984289417)) (lf 35738356162593) (lf 68725987057693)) (node (node (lf 88520954929301) (lf 1157564759124345056) (lf 88520954929301) (lf 88520954929301)) (lf 16040452263) (lf 1468229558850879559) (lf 15369789635)) (node (node (lf 10805829787) (lf 3309875) (lf 10805829787) (lf 10805829787)) (lf 252231819058266134) (lf 6241787981) (lf 7047274537)) (node (node (lf 99517145063587) (lf 109962437656616) (lf 99517145063587) (lf 99517145063587)) (lf 12550750362) (lf 51132995624981) (lf 139104127590573))) (node (node (node (lf 10403094675) (lf 6577340466) (lf 10403094675) (lf 10403094675)) (node (lf 129204361732267) (lf 1785946) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933327044768) (lf 123710025195679)) (node (node (lf 7969822186296669536392) (lf 3293449) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106114751783085) (lf 3837319124235667931144) (lf 128108474425541)) (node (node (lf 35736342732825) (lf 3342661) (lf 35736342732825) (lf 35736342732825)) (lf 3825655861) (lf 6375989319) (lf 132506789404873)) (node (node (lf 30239724216359) (lf 1474612) (lf 30239724216359) (lf 30239724216359)) (lf 68723570810925) (lf 1777753) (lf 69826572574767))) (node (node (node (lf 86321931657363) (lf 2072812) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009387) (lf 128657893703776) (lf 4094009387) (lf 4094009387)) (lf 1017924579749298371) (lf 436900847076180000)) (node (node (lf 120407194820755) (lf 3227925) (lf 120407194820755) (lf 120407194820755)) (lf 3557187619) (lf 128107668971721) (lf 495453140528414790)) (node (node (lf 123708011454617) (lf 3211615) (lf 123708011454617) (lf 123708011454617)) (lf 3825541145) (lf 62127843434569) (lf 60480320782378)) (node (node (lf 127005338427555) (lf 125356540198966) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705591) (lf 119311240331416) (lf 132507192058063)))) (node (node (node (node (lf 11275534473) (lf 62129789599792) (lf 11275534473) (lf 11275534473)) (node (lf 128104447402149) (lf 1572928) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866543) (lf 53332555817037)) (node (node (lf 100615985504407) (lf 1153061708313116862) (lf 100615985504407) (lf 100615985504407)) (lf 4228243495) (lf 125907840344261) (lf 6913040483)) (node (node (lf 87971467575444) (lf 3162411) (lf 87971467575444) (lf 87971467575444)) (lf 270246767524872212) (lf 129206509461699) (lf 9076843046387410583718)) (node (node (lf 1351717) (lf 1245208) (lf 1351717) (lf 1351717)) (lf 33539064487979) (lf 1080978823360118984) (lf 132507057873069))) (node (node (node (lf 1695919) (lf 141303419314385) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 131954818023496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 292768064398032928) (lf 105181121517887267174711324)) (node (node (lf 101715094462601) (lf 1157563658807279808) (lf 101715094462601) (lf 101715094462601)) (lf 35737416622121) (lf 127007486189767) (lf 15504007331)) (node (node (lf 10671579287) (lf 3195197) (lf 10671579287) (lf 10671579287)) (lf 135802505339063) (lf 15906480331) (lf 62129454227497)) (node (node (lf 125906229436579) (lf 123156577386536) (lf 125906229436579) (lf 125906229436579)) (lf 35738222026781) (lf 414379549934633028) (lf 9298240007368015970476))) (node (node (node (lf 29138736029715) (lf 17114783927) (lf 29138736029715) (lf 29138736029715)) (node (lf 102816082649251) (lf 1917034) (lf 102816082649251) (lf 102816082649251)) (lf 5033730115) (lf 140202699612319)) (node (node (lf 50031738724379) (lf 3244301) (lf 50031738724379) (lf 50031738724379)) (lf 132504104607919) (lf 119310502125765) (lf 130307766132933)) (node (node (lf 10625612834976808796184) (lf 3342663) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 31339772715033) (lf 14027448519) (lf 132506789388457)) (node (node (lf 56628540137507) (lf 126455917625396) (lf 56628540137507) (lf 56628540137507)) (lf 1564735) (lf 5973385289) (lf 69826438324303))) (node (node (node (lf 117108525670547) (lf 8523726910) (lf 117108525670547) (lf 117108525670547)) (node (lf 270242368941539364) (lf 126459138850916) (lf 270242368941539364) (lf 270242368941539364)) (lf 46734412128323) (lf 123710025179345)) (node (node (lf 981871590655615122) (lf 3277079) (lf 981871590655615122) (lf 981871590655615122)) (lf 3691405331) (lf 8560262138234951729288) (lf 131407277777123)) (node (node (lf 1008911880453079192) (lf 3309923) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 101717107974297) (lf 62128917192781) (lf 131407546245291)) (node (node (lf 1035923583082487970) (lf 138550679928886) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 69823216672799) (lf 52233044189259) (lf 140203773485287))))) (node (node (node (node (node (lf 141841429446674) (lf 140203773452495) (lf 141841429446674) (lf 141841429446674)) (node (lf 26940786663461) (lf 1523770) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405487) (lf 423388948615282714)) (node (node (lf 117110136348821) (lf 141304358953151) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906250925) (lf 128658296356966) (lf 15906250925) (lf 15906250925)) (lf 55531042054213) (lf 141302345490593)) (node (node (lf 4093878299) (lf 3178785) (lf 4093878299) (lf 4093878299)) (lf 31339638579221) (lf 58829979639883) (lf 135805324288199)) (node (node (lf 6644080675) (lf 3342703) (lf 6644080675) (lf 6644080675)) (lf 106115288703129) (lf 114912858317001) (lf 131407411962027))) (node (node (node (lf 147339658756124) (lf 132507192107217) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104447402121) (lf 128655746220096) (lf 128104447402121) (lf 128104447402121)) (lf 9371810785588751548590) (lf 51133398294557)) (node (node (lf 100066162565266) (lf 141304358904033) (lf 100066162565266) (lf 100066162565266)) (lf 11879702695) (lf 1026937276696404162) (lf 6913024067)) (node (node (lf 6375612447) (lf 3178801) (lf 6375612447) (lf 6375612447)) (lf 12148048020) (lf 1053962173398221003) (lf 7047274597)) (node (node (lf 55528357437477) (lf 131951596797976) (lf 55528357437477) (lf 55528357437477)) (lf 279256166205571098) (lf 5704933443) (lf 139104127639725))) (node (node (node (lf 3422724115) (lf 8892402629997261095088) (lf 3422724115) (lf 3422724115)) (node (lf 58827831877675) (lf 123159530176596) (lf 58827831877675) (lf 58827831877675)) (lf 106115691323553) (lf 69825498701903)) (node (node (lf 119307817394325) (lf 3227907) (lf 119307817394325) (lf 119307817394325)) (lf 62126769446957) (lf 126457663250626) (lf 55531981545509)) (node (node (lf 14966841503) (lf 3277119) (lf 14966841503) (lf 14966841503)) (lf 1107989974287311014) (lf 1695823) (lf 7584161833)) (node (node (lf 810742502202319010) (lf 138549740404776) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723570860077) (lf 119311307415701) (lf 69826572574827))) (node (node (node (lf 29139004497941) (lf 1024060) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053937981860438178) (lf 125358956118106) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 3615931174303144902723) (lf 1144036915530023070)) (node (node (lf 87421711769747) (lf 3211535) (lf 87421711769747) (lf 87421711769747)) (lf 864788446912544936) (lf 128107668906183) (lf 1062977070778040484)) (node (node (lf 123705863954589) (lf 3178833) (lf 123705863954589) (lf 123705863954589)) (lf 4362543157) (lf 16040714443) (lf 1049465172316979368)) (node (node (lf 96218610196643) (lf 102266795671606) (lf 96218610196643) (lf 96218610196643)) (lf 35738356211759) (lf 5973286937) (lf 110621361578709332567638062)))) (node (node (node (node (lf 13020446866) (lf 8855513644349823500462) (lf 13020446866) (lf 13020446866)) (node (lf 3837174995301750325284) (lf 126456320278586) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691372703) (lf 122610245001371)) (node (node (lf 1237015) (lf 140204310388959) (lf 1237015) (lf 1237015)) (node (lf 3288719403) (lf 131957099724906) (lf 3288719403) (lf 3288719403)) (lf 112713432342723) (lf 1153045214564909264)) (node (node (lf 6241394717) (lf 3195173) (lf 6241394717) (lf 6241394717)) (lf 33538930286629) (lf 113813212455107) (lf 131407143526567)) (node (node (lf 11208532131) (lf 92369177608216) (lf 11208532131) (lf 11208532131)) (lf 864792845495992472) (lf 132505178595529) (lf 1071986469458690218))) (node (node (node (lf 13691617436) (lf 132507191877809) (lf 13691617436) (lf 13691617436)) (node (lf 101716168319113) (lf 116561655005256) (lf 101716168319113) (lf 101716168319113)) (lf 9371806279240076607646) (lf 68725987057749)) (node (node (lf 3246879172297385738248) (lf 141304224686273) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 12819226795) (lf 56629748359235) (lf 106993846205060452603936802)) (node (node (lf 4228112407) (lf 3162419) (lf 4228112407) (lf 4228112407)) (lf 34638307581975) (lf 5167996997) (lf 62129454243913)) (node (node (lf 10773348923201055662114) (lf 100066832859176) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 12752216234) (lf 12470404363979179180050) (lf 139104396091597))) (node (node (node (lf 5570224147) (lf 811091) (lf 5570224147) (lf 5570224147)) (node (lf 10994736874783114616866) (lf 131955623329876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1153027620231119024) (lf 12913153249393756454942)) (node (node (lf 6789122479188201341064) (lf 3178761) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11216124835161333678124) (lf 44535120453641) (lf 55531914428452)) (node (node (lf 35736342749209) (lf 3195205) (lf 35736342749209) (lf 35736342749209)) (lf 1515577) (lf 7449747535) (lf 132506789404901)) (node (node (lf 1368103) (lf 105565196386356) (lf 1368103) (lf 1368103)) (lf 68723839311925) (lf 118761551593620) (lf 62129856897103))) (node (node (node (lf 10182836931263069331474) (lf 17181941996) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1417261) (lf 139652607492186) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 53332690018385)) (node (node (lf 120407060603027) (lf 3326223) (lf 120407060603027) (lf 120407060603027)) (lf 1080969475564863656) (lf 128107668906181) (lf 1892455)) (node (node (lf 106113677893785) (lf 3277139) (lf 106113677893785) (lf 106113677893785)) (lf 35737953443865) (lf 8781650092566125297862) (lf 61030076801067)) (node (node (lf 127005338443943) (lf 1490998) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956063) (lf 123709622395033) (lf 132507192090831)))) (node (node (node (node (lf 145140366901257) (lf 1974385) (lf 145140366901257) (lf 145140366901257)) (node (lf 97318121824421) (lf 139650460008506) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309487) (lf 14698496154)) (node (node (lf 1252030385236402194) (lf 1153061708850118878) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 3154468903) (lf 139654083887216) (lf 3154468903) (lf 3154468903)) (lf 125907840311491) (lf 9445746397715736690848)) (node (node (lf 10805813403) (lf 3211559) (lf 10805813403) (lf 10805813403)) (lf 270246767524986900) (lf 129206375243971) (lf 9076870068535266394310)) (node (node (lf 15235080355) (lf 105563317338136) (lf 15235080355) (lf 15235080355)) (lf 1531963) (lf 132506252353741) (lf 132507057873125))) (node (node (node (lf 148439304618014) (lf 141303419347153) (lf 148439304618014) (lf 148439304618014)) (node (lf 128105521160329) (lf 125357748158536) (lf 128105521160329) (lf 128105521160329)) (lf 35738221944865) (lf 68725718556749)) (node (node (lf 119307280507029) (lf 1157564759124345024) (lf 119307280507029) (lf 119307280507029)) (lf 16040583343) (lf 1468229558850871362) (lf 15369789603)) (node (node (lf 10805829783) (lf 3211577) (lf 10805829783) (lf 10805829783)) (lf 279253966913847318) (lf 6241755205) (lf 57731273269289)) (node (node (lf 125905424130211) (lf 116559507521576) (lf 125905424130211) (lf 125905424130211)) (lf 104466155389082) (lf 46734814781461) (lf 9298240007368016167116))) (node (node (node (lf 10403111059) (lf 2023651) (lf 10403111059) (lf 10403111059)) (node (lf 102815948431523) (lf 1835104) (lf 102815948431523) (lf 102815948431523)) (lf 1153027619828400288) (lf 140202833862863)) (node (node (lf 7969822190145161576584) (lf 3326217) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 132503030849709) (lf 3837319128084159971336) (lf 128108474425509)) (node (node (lf 53328528777241) (lf 3162439) (lf 53328528777241) (lf 53328528777241)) (lf 35737953558569) (lf 7449731143) (lf 132506789404841)) (node (node (lf 56628003282983) (lf 119858847760436) (lf 56628003282983) (lf 56628003282983)) (lf 68723570810909) (lf 53332287332425) (lf 69826438324327))) (node (node (node (lf 99516071190675) (lf 2089087) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703013) (lf 131956428636256) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 436900847076114464)) (node (node (lf 120409073901723) (lf 3277077) (lf 120409073901723) (lf 120409073901723)) (lf 3557187603) (lf 8560262142083443769540) (lf 495453140528414758)) (node (node (lf 864779649745649816) (lf 3277151) (lf 864779649745649816) (lf 864779649745649816)) (lf 94298575369917379513745432) (lf 62128917192783) (lf 58830449360938)) (node (node (lf 127005875298467) (lf 126456051843126) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705583) (lf 123159866572952) (lf 132507192058031)))) (node (node (node (node (lf 13423018121) (lf 508967238012370992) (lf 13423018121) (lf 13423018121)) (node (lf 101716705222823) (lf 119859653066816) (lf 101716705222823) (lf 101716705222823)) (lf 140200551866527) (lf 68725987057755)) (node (node (lf 100615985488019) (lf 1148553160883421374) (lf 100615985488019) (lf 100615985488019)) (lf 7449468967) (lf 125908377215173) (lf 7181475939)) (node (node (lf 1302559) (lf 3195179) (lf 1302559) (lf 1302559)) (lf 101716973625493) (lf 129207314800843) (lf 9076870068535266164902)) (node (node (lf 29139809902627) (lf 123155503644696) (lf 29139809902627) (lf 29139809902627)) (lf 34638576115755) (lf 1080987069898670284) (lf 139104127639781))) (node (node (node (lf 13825851550) (lf 141303419314353) (lf 13825851550) (lf 13825851550)) (node (lf 8560118005452542083208) (lf 138551887888456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 292766964886405152) (lf 1826911)) (node (node (lf 119307280507017) (lf 3162371) (lf 119307280507017) (lf 119307280507017)) (lf 62125695688745) (lf 127007486173379) (lf 15772442819)) (node (node (lf 12819095707) (lf 3244349) (lf 12819095707) (lf 12819095707)) (lf 135802102669463) (lf 14027432133) (lf 7047258185)) (node (node (lf 99517413531813) (lf 125355600674856) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311931) (lf 414379549934632980) (lf 9298226494919463764140))) (node (node (node (lf 46730922074131) (lf 16577781943) (lf 46730922074131) (lf 46730922074131)) (node (lf 129204361715875) (lf 1966192) (lf 129204361715875) (lf 129204361715875)) (lf 5570601027) (lf 1144037465621479630)) (node (node (lf 50031738740763) (lf 3260685) (lf 50031738740763) (lf 50031738740763)) (lf 106114751766697) (lf 128106595147973) (lf 130307766132901)) (node (node (lf 10625756950164884652056) (lf 3162443) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 3825655849) (lf 14966989007) (lf 128108474212521)) (node (node (lf 56628540203047) (lf 128654940913716) (lf 56628540203047) (lf 56628540203047)) (lf 35738356244535) (lf 5973385241) (lf 69826438324271))) (node (node (node (lf 117110136283283) (lf 8523595838) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686315) (lf 128658162139236) (lf 11879686315) (lf 11879686315)) (lf 55530505150531) (lf 141302345490649)) (node (node (lf 981886983952621714) (lf 3162395) (lf 981886983952621714) (lf 981886983952621714)) (lf 3959840803) (lf 8560262142083443769480) (lf 128108608643271)) (node (node (lf 1335331) (lf 3342697) (lf 1335331) (lf 1335331)) (lf 106115288719529) (lf 62128917192777) (lf 130307900334283)) (node (node (lf 1035927981128999074) (lf 139650191573046) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 96111964126363120197550110) (lf 51133398278219) (lf 131407411994831))))))
set_option maxRecDepth 524288 in
private def p2437587 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32e61ef83309467121c5194cb7836e1b9a65ac7fb083a2262659c2db0ff6212a658c423113532be17982f113cd32b634e869f150d23964c588e4995711ac2924ca9913e225c20588bc9303262c4c04ca785e60c52652c2c91041328e39286c899431ff444b4c9f8f16186264ec2c90879326e35287d71891326603f8322992f0bc41aa8332992b1e2c1db4c93838608e2648c48709a5323e3588858991b0e2c2264c8b87ba21f2644c1a9063131be45087f318dd321e0f58718990b004c1084c838afe134a640c4d1042931fe321887a98fb1ac40e187530dd131ee1f2887c98b331643754c7985e60c5a63bc75b109931d63a986e491d323a401b4c738e9e1b92638c6ad10a931be42d889698db1ea460e4c6b8fae21ea634c3f510fd319e4528bb098cb0c8c19381c30725318e447878c98c31f1435286f496231b045884c5f8afe17843394c5d85e20c52617c4ad185d316e03f832698b3070c3b44c578bca30e262ac38d010a0e4a629cc3d10b131460d48b2097432e8442447878f0e0eda595c4b3165600da627c7cd10f531362ed8c38989701ac18c4c4983b21bda623c1a9062931162ef8bde98871ae43c64c4187720e9261fc0cb0182016261ec00900161b0a61dc47108da13ea61cc15b0ce930de34f8be2986b0b2440d4c33890e16f2618c19310b130be3e186f4985b1f1c43d4c2b8d3e1b2a614c73f1645309e0a8867891b3009c285895f11b130960fb8720984707dc38e4c218c3616fa60fc15b17053076450886c98371b0c42c4c198fae1bd25c0c4871701305e17c8332982b15fc40c4c138afe2082608c7d70ded303e1bc8456981b12143644c0b86022152604c1d90df1301e3188c058b4e16a456a4c0387be0cca600c69f17ff12243644bfd8d3e2fee39c86c8918726344614bf982b22b86570803697ef0bc41994bf58fae2e7a5f9c15307d210f25f8c067062d2fbe0e786f697db0d9c17983b906292fae46c802697d318fc34a4be7878a21a25f2c62f10c92f8e39f8bd895b70a6c12648c191822b6a5f0c3dd08a52f7e03585be97bb0f3c4344bdb80d60c5a5ecc4870d912f5e01b87e511da25e44c2495f9316257a5eac46b0a7612a25e9c8af10e12f4618c834f08ad2d862cb8b60979f0dfc5e6c1f104812f2e2a0853f0dc92f260fa871c978f07d438c4bc586fe0d1a5e1c1730d252eee5dd8bc3136a1cf451b4bc38e921cec4df4bc18fee212a5ddcbbb15012efe35886e8977b004c0594bbb947a1d0c4e24bb9977228e43a189c097731ca439589b4976f04dc0a18452976b159c2ad884a97671fe42c7884a9763104444d4baf871605d406b4bad8bde1a5a5d5c4bd0e2d2ea616e842e961b1fdc5864ba78eaa1c625d2c2e5089d2e8e3e1887c97431f0c43d4b9f87d621f25cec6b90e2d2e6e0e7834a97330fac43f4b97859208525cac03707fe251e4758983128d2e4e42b8b9183861d74373493d931a24f25c7c3e510fd2e3635988589717070c3ae86b30f2e1b9a5b1c54d16c52cd61c28b349713056c0594b8785b21132477c38505ca1132466c037119a23ba5c2c3c507492e0e2bf8678970315fc26c4b7f81f20eda5bec7ab005d2dee3f0887a96f3127c3724b618f5621323d7c7af16c12dde42e8411166d2dd63e6869d0de92dce34e86f896e310141a44b6f83e21c625b6c41b07612dae403889696d31f8c43e4b67856600fa5b2c6470cf22d8e2a7887a96c31ec40174b5f893617225aec2f9066123fe4c588fe96b718fc43f4b59828e10b25abc87f0ab221f25aac03701ca239c480c98d12012d4e287847496a30f7443f4b4f85ca11525a6c7f90b2221225a5c6a50ded2d26250802e968f0efc4344b45892a17225a1c7b5005d2d0631f887a967f1fcc44c4b3d85e20c6259dc40b07612ce6321887e966f0de41a44b3585ca115a599c37b06952cc63e6887c965f124c0074b2d89621bd248cc98912312cae474895b9312256a594c6a510a92c9e3eb887c964b22b44364923920a260c4914b23890e1b32590c69d0d952c7e2e38326963b0a3c1264b1b92be262c4a64b198dd21b9c2a187ad005d2c5e37486e70a86128a58ac56b160d2c4e404856b007d2c461318794961f1a7c3b94b0d8fea00fa585c7eb0f292c2634f8770960f0adc01f4b058d3e1de2581c53d050600ba580c53d0c2d2bfe35b885895fb1fe4450889695f7267c03589d895f31f1440c4af780b616fa57ac0e907612bce07c861295e310241d84aef83b20cc2576c65d15d7196c01f4ae990b62b9e35c885895cb01942df4ad3800e06ac5694ae38a7a00ba570c8e715bf009c462c8c511b52b763e286f695b722fc0034ad98d7e14843c94ad780da2b560038ad3804e22fc4c588d895a31ce43654acf91ca262c4b34acd8f4e1e940174acb8a3e2b2632d8610958f0fd443e4ac5879e219a561c48714692b0625c8abf8a3611d255ec1dd03be2aee0038037118626344734ab991ce00da55bc46d08d61e3255ac38301ad2ace0f5871c956307c438e45cf810a173a557c1c30dd12aa64ee872d13c12a965518aa51552070c556c9e906e226ba555ca4b0e5a293a554caa506be0d6c0e189b2954f295c2f08a30954b0d3c1908aa3954627a41b389ca95470d541ad89ce95432a8453e872d15012a86393873915112a7e5218a9d8bb2295a54dc119005d) (q (ReplayFast.packedGroup 6 0x38666358a729c2f187470ac5790ce5384e37486e50512071a708cbcb0b35383e16484389c1b0f040d2831492fb0b244be4e0b951e15fc51d4e09949a30b45274ddb988a376a703c3f515dd381616483630871380e1fa83329c0315ac2604dff8e8e0b246094dfd893211d26fdc2bf103d37e64388a609bef0fe41fb8ae084fb1a7c42a4247834e0eec161824704f903860708ad49beb23d446e4df3809618326f8cacd10dd37be2468ded800e25526f5c87f14c537a617988549bb337640714de7918e240a6f2c8fb11d1378e0ae88cb121537863168ddf891216f26eec90702b9376e2d2861b0ce619d45b188df1216057408186069bb3240455c4dd793720dac4ea4b658cea2d943168ae09bab37541b88367135937564d9836b139d374e43f8dd187ca28726e7cdcf06be0dac4e54dcf935a0d544d74a09877228226e6ca6314ae190c52a4dcb84aa1e426e4c55f0ad213fa6e3c3df077e10e26e2c9b30e7a28a26e1c57d0aee2b826e0ca5d14be296c3e287729b7f13a427788469b7b021c1914dbb9b7626bc1ba89929b770d841af898e9b730dd400982149b6f2a143a089c89b6b04ec0bc4db38f7200bc25086ea9b630ac415a819a9b5f07d43904dad84c634f43c74dab9a7a1e326d4c03d0aca1e544c182649b4f1d5438b4da58ad2159423a4da3828a02922d0c55f0b4136864d38ca5131d36462b484c698231a946084cd199a236426cfc3e507ea27a2668c87f18d233426cecc6913f630b44fc4d9b95262a5c5468d998f8a1dc26cbc14101f536565498d8f1509364e65686c89b2328045cc89e69b1f1a7c3644c09950a272454689ff0d3a30226c6c56d1026362e01c86648cc71b0442c465f8cc600ec32f4d89905220c43c64d878d7e21626c2c1450141360e24d84f89b03124427c4d7f828a029a6bec6bb0e2d0d5e1ab89af06b2263a1abc36f06ae264a6bbc2ad007d275e6bb8a5692df25bc4328867078a276430f89d69af70ba41438d7984fe1e3a6bbc5e5133935be235849517b1311e01580fa97b31e344c187c092f306444bc4b758a42146425285c892df25bc4324a0985e60d8c623498d87be0d5c21c498b8d6612644c4c52108e9260e3c682830f2925f60ad836f087d25e614081c692e30be41ef835715dd25be505861f141125860d38b2092971c945ba4935880a0ec2499c2a51add009e4a58026800f252c00349159296245246bc94b11ad00de4bc803691ab25e446a48df9306237a465c983119523264c188c891d7262447548c79312231a488c989122123ee4c488fa91eb262447a48d39312234a181c98d060524c64c68970925f26344b0491f931a247a487c98d121d23ce4c688f291db262c476491d93162472357c97d0d5d16be4b785ae860724c418148ed925e0c0a475c9330605238e49a8302806f23b401b48df91d600da013c8e3004d237646e80269197237c01340079196001a464c8c9000d231e4638006928f1f344a347298e522f62661c69d198535163598d4499b71c9466d4b3f90b62cfa66cc85f19b133061c08cc09aeb217c6474c518e5631425e4c6bd17912c2e35c8b0a9a070a046814d73870a33aa633c85d18cd2c761388b1c995714ec6554d71836a06fc13348bf8d3a1a9c3548007035e22fc4c5890c9adf09fc1754d6d82b60d9421d4d6b8036035a6b4c7c710f9359e28f86109acb161c27c4d638d2a1a3c0ba85f49ac315b42af884a9abf21142b0884c9abb147c35c87ff0f19356e00d84fe9ab3147c2b74d57843613ea6aac3fb10f9354e00d80d89aa307040174d4f92be142a076c0ed001d353612287729a5b045c22848e790b6226246dc7dd006e239c4c688db1a59352e3cb8d498f1a211c6a3c55b0a72166a6a2c7a10f1a14ec3724d4382820ec26a0c7f10fde00fa69fc25b005d34f63cd879d005d34ee12d83ae9a73044c43448e591ca00da69bc5130f1934d614182669a67195c44e4d318c6a34be1eb88689a5b219c43283d707aa18cc0134d2b85420a7c1984d2987fa349e324887e80cf019c1eb83169a4b0bc41aa8d2387ae21a4690c113062d347e68d803e9a3b06441d74d1b81e60ec2470c02712f22382079c0f3001d346630f8a449a2f21142a0884a9a2b0aec1214d138c8630b2688c17308a5343e34e8a489187230c003495392f2254a686c2cb118b009c46289289a17009c24588dd12a326244a84d0985260a441984d0784c20eba4a7c98d129d341602a81190119340e0c881cc9a03006c0674cff8a9e208267ec195075d33ee35986b704ce0eba67cc281075d33de3fe889e99eb077435486f6928f1f3c3e88037128e1002567cacf006d33ce13183ae99e315b401f4cef99d21132676c4930dc933ae0e1832099d304d408b817899cf09145874ce58c3e2192671c8b30b32212a5bec49d0dc91ee63d68b7c8f6f1edc01687b899c30b2c66fc03711ca249a4abc98b12ad337636586d10d42122a66dc69d0f9a1bda66cc1f1068d335e39e8c3499ab0be41fa83a499a72b1c43e8cd187ca27a2214c02b00521eea213c4290072109a5b7c85f16dd333e31a8869021a19d2611c6bd10be308a666c4c10aba15ac4234ccb88322c52664c2b104cd331e30d864318ad33162bf87c50e5e2062661c7270df13306207809d069132fe50883bf144d32f62a0859a97b31a745ec4cbb85f2) (ReplayFast.packedGroup 6 0x289c106c1a90e8230aa030c6470c920fdc43c8ecd11be242c50e891f0a060bcc4578a5f1c420f0c65383170752067c030824f11861aac3b8405f80be295a081c8df12ee193a02fceb10206083443f83f907ee0f9402f89bb136e169430d85d91bb5017e43f83e507ee0fe443d836306d2017c5288a45143617944578e43149e1f4c5aa8ecd15be370c30e867280bf017c72a436390fe0f9443d8a9d14a2291450d836b115e293c3e98ecd1c860d8c3108e3e86c72a7c189c87f07ee0fe443d87d311be242c1f282f31d5637741e18316841b190c3248647137629b452285d90626390c768820d07ee0f9476688df143e391448588af02ba29ac6e1867a82073ac40818363137221fc1f283f707f221ec2bc836900be294450d8e43115e293c70487470fa62d5455c8adf0a6e118472b8a4888c31e7c43a405f8c6218b403585db06d221fc1fb83f910f60bcc72183190352067c02f88e116f61f7471d84608af321fc1f283f707f221ec179857914a2286c1b588af149e1f4c46f890b153e390c7558d2187863482755c15d17e3370c33c45798c6221fc1f283f707f2390c2bc436393720d8c5f84e8f90f220625f8ca430c8e17e47218e451d9a08361b58e8f0419040e1798eb102062fc443f83f907ee0f9475589c7136e26cc1b685d900d622bc4e28e6d062e19cc1e08dc29d5721fc1f283f707f20da472a8a511436179472188af149e2d547554e5590fe0fdc1fc8e549da7067c18c4e558bb639fc02f4bf18bf20bcc324864706c6271c4db836d0bb201ac2e28e6d062e0c6423b83b9078206744d988af138a2fc443e8b310f8e39544e089c3137e1ae4743c79f0dd52fc6323864907ee21e44728dc3124e0b2c40e436386c6290a5aac2f307862fc21b1c5f906270d8c035836905e60c4c18c436387ee191c324805f80d60da41798e430632067c02f410393723ac41b1887f10f60fe41fb83e50f862a745288a1b115e293c70487d30f9a239452589070d722a7c179867502ba04041e18103159a0ea4122878e953b21fc1f283f707f2390c768857886c7290c75885d9153a3b44323864905e63a1c1dc836308720e9415e85f915ca2d52743c5f9041b0dac743820c953b2a74768c36b1cd92a7672183e507ee191c3248a61153a287445788e51da2297a710cdc31c413b466e189071c413b3e1e388669bf71f546fd4ecd87f20fdc55c4e0385f2380a758ceb113a93b2e03e811c9d9317b475c4ec7877e056c21d4d198c5e34626eece7f0cea23940858ddc9d8b292c3e68a4e9d8704a402580e49d8304bc09280b09d7f1a7439586cc9d7b18ec46589729beb37d40384e158c6638526f1cadf1572191c73f8b630c66378c33c4ebb8a32166a75cc49f0b913ade6538e0d033e2b5275ac4990b9116be00080050b5d1dbe3b7824e9d6701940724eb19bf23abe1e288669d5b18bc5f34e7f8c8e39fa755cdc30ce53aa64f087cd13b93a9e4ef87c713c13a960ad899080c717644728ab91c8a3a642df85bd091212045f58063118511f624384d480bf17644728ab91c8a017c74c85be80bf01a402f8beb08fa230a751c92f15713a8635186a111853a7e3eb8a749d3b29dc3e38a749d3739145ef8e998b4e16a44614e978096025a74ac6b30dcd3a4e4728ab911d2231c5f58e4508f93a460ca82649d1f0c4c5f64e879c1a39b40cf83131d0e0fe41fb88790af13a0651683df13fd2d9624385c08af31764740815d16c9083617985d9063201ac0328e0d1cda21f443f86490c8e3a3c74288e51572233c483892717d62404722815d01ca19ec1d585790afa062400b82cf04193a3e14a829b053e08341d5820f01ca1d2c48188d3002d3a2e06d86128d5f0a5414f820e88c321542e084610d5d3a162ec8e848627176443f86470c9221f4736819f05e63a2c0d2819f03520bcc3168e451c76238455c88550fbe1f8c14d86af08c20e8c18985c09d172b9474585a70b7a3a3623088549d172324463890511d2039414d83aa9cab068c73682f315ca3a2c1898e549d1716fc2e28e3709122faa744c8e515722fac72284890b893a1e2ec8e6d10f621f4324864707ee3a1647288e915722fac722847d118e2b962d48ae488fb169c23e85bc9bcb0ccc6958de5012939561d28e5507453a0e2de869b08ee1baa740c907121223947228e7f96c619ca73ec4870da139ee3e38a5c9cf31f34512492381ca248c1274e7795021f1c53f4e75944e1f1c5144e738d3e2972738c6c104b21e3a737c3b902a610ea736c2f3078639ae03683169cd3004c1094e67923e2ae272fc6b10f2e397a732c6b30f461baa731c01309b139863588e5f8e9e1b9a72ec57d1031396e0fa803e9ca70bcc1f283b91ca539660d48ca69caf06a43684e5585362d52729c317074a10e46b6843b008a040c15e807111ea23a2728cb8f1435393e2b28caa9c9b1f7c43e4e4b8fd61c5a724c7c7158d391e53987cd14ed3916318862d15bd390e1b58e0d85e63832720c319109e16dc3664e3f8c3a2b7a71ec7cd158d38ee0cf81a5180938e630d85a517bd38de2d385a9118138d63168e149c6715fc2f1867297bf176c5ef4e31971e273a717c5ad118d12de22d84b69c5b15fc715c7c7103138a616782149c4f1d2c51b4e258d56388e2d588549c43057433d4e1f83ae074c55d4e1d87720c5a70dc1590ce9))) (q (q (ReplayFast.packedGroup 6 0x213c2e0500d8c5e21a2805c4810b7940262d286250b7d401e2bf881ea00b10741d7500387960c54800c277087106360d1818c9fff0f340ac843a9ffb1d5c38c4ffb85e20d446014ff984c20eda7fbc5550de93fd647c80949fe70fac5d14ff1856e10b27f7c261083a0eda7f6c267076939ae1e68e6a9fd721fc5ab81029fd30fac5984fe79d322ae27f2c7c7161d3f8e3ee88e49fc32d8c2c04fdf8ac61c827eec87b0aa618327edc3fd066604c443f4fd99cae3f5e29b88649fab01140714fd387fa3f4604983329f9f190c43f860707ba036c1d8494187b6232c4a04ba5915e2e927e6c63710c93f2e2a98fc988ba142a7e3c4430d253f16465894107b13f0e32e86109f8300640574fbf8e7a3c5a737c3e31cdd349e1fc8d2697b70db45ed4fbd887a043421c4fbb80da16fa7dcc5a518893ede3e9864710f53ed61608d2b10353ece0f782d905713ec645888709f5f07b420683449f5b06ac1e583149f570fec695887c9f5309843c74fa790aa3e9636385c09f4716ec18c4fa182ae19ea7cfc74103521b2a7cec14702820eca7cdc63f18d13e6671b8f97921a06b27cac6a10d4623027c9c1d9041d2636164898c9f23036406a813702f53e3e244848115a93e362b286169f1704ec0bd4f89835630aa7c3c7a30f4200ba7c2c02b00521efa7c1c19d064d3e0607886169eff11a42634f7d85060ed27bdc1350d210a5e14b818904993de61d883b5055e34d27bbc1c30dcd3dd61648747103d3dce34d8f719e7a1b22776c5811dda25a2784c86710ca0f4c1e885351e113dbe42883149edb04ec0bb4f6b86fa275a7b4c41b075d3d9e297848a95a7068c5694e4b8d72392a7b2c3d510cd3d8635182f510a93d7e34e87250f9a1bd43e6887b0aaa3d8443e8f5f02661c9434e88cd12ba1b242aa845b09653d8e56f8f549ec31f34392869d1032132c3644f5f853a336a7aec3c5062d3d6e1c383209eb31aec7abc6bd001d3d562aa8f5382662ae27a8c333053a0cd27a7c05d05ee0c5a7a6c75f003613f256ec6a515b93d2e36f86e10a893d2631f868e9e8f192c5bd4f458bce28c27a1c7eb0e3139661b58e589e8305b479fc2dd007d3ca67578f289e7b11dc2e44f3b894231ca79cc64b10f53cde2cb86989e6b0b8c2294f338b4a181a798c5e71cc53ca60728f291da93cbe17188489e5b016c2e64f2b82ea1142794ca611e4f22b44384f258746060c139824e9e471ce44df4f2180d602b2072ceaf01c93c7e314862b1bed3c7616084389e370d945ed4f1988de158c2604f17835230aa78ac87b185a1f3454340e581ca26e2789c3f71e231f5443e4b438f662d0a787cc2d14b930663528c189bf308541088291059d03960728df89e131604013896c9ba305d41c0845081cb3b54784836b1e1e37440724e0d8906241631185bc81cb0dac1798a2907ca0ee47068bed062e0e941d18b5710fa067c0968045020a0a6c01b88df1572230c4928905049e38940724f0f86d637445c78a289e1b2d8c2aa84d69ba3374450e83b91c1d3c2e2f48eb89e1322c45304f078976003a782cecf1dfe3c0e5f58f018c66219277fc6351cab0f244344e338afe178c7198e150cf218d472a4efd92a2237277dcccf1c2a2faa14fc295053e084a77cc36f1def056c21e4ef58d52074c37b4b9d8d721e7c3a88b9d0f1d3bce2e48ef188d63bbe29d84a49ddb253c56f81a719b93bae3098ee98af2174276aced513a93b9e46988dc9dcb0f841f18aba9dc7056c0384e839d062152770c159022619d276fc05b0ba13b7602180949db71a745464ed98526084a76bc6a112a2122a76ac05f14c537766ee815e9da315fc4da4eb1858a206a755c8e1124938161dc8e049cab05445704e539b2e185a721c5630a49018603086109c7f127c3ad8e3b8f2e1b92710c8f500e1017e757805e9c130dac4dc4b9d92f21b9a1b1c62106c5017e02f8a5692ef15ec40c436381ba181a189c521001d017e530805f137101860a0861680bf017c0308eb1173a0d8c1b58e43185a0bcc18985d50bc2173402d83190352296475c897686c73ac4030836282bb05746eec8df1215376e33c85350ce92e765ce83629a4307e43904b9d86d61794721887b10fe1d1c61687d316aa3b3456f83f707f2370c33985371cae29742308a58953b07cc1a34a4594fa29fc42f8b9c92ef118451d457982320154044431390f61f4c43f83e507ee0fe4189436392ee21fa189c31311be15e44858eaa80c329844dc80611d62390c522887d06c6373225bc4d7096e13621b1c63f05e6184c06d83ab074a0ee443a829b0c7e184430986470c922ae41b1891f14be1f1c52e824f0a422b340bf8a6b81de003a522ce431d620db45aa887907ca191c50e8ecd115e2b7c52f857d13771d1c40c406180be01844dd8a60943f07645ae49bb8baa26ea4bbc3e512ed26ee31f83971b9a17242e686130c22046402a80fb08d614ec01d852511e72b3443a406180be29840308eb11b9a26e41b585791c8618fc30980db0cd6191c32485b105e6394c4dd887d07560a6c43a8ab911e6247c1b18a5f0f8e093c000819f00e20c624ddc9770e8e3a3a4bbca5f115e28722bcc2f31a4101867588dcd14c218fc309861101b626e41b58e430c8e19242d882f31ca6018443e83a507560f0c14d887511be242c7108a5f06c722bc3d487991446) (ReplayFast.packedGroup 6 0xfa8e1c27f05cd470634281731a7a21225e2c1ed178946fe0a98dc2a37b07ac11f51bb83f21c628dcc56916cd46de5f5891d049946d6328803ea23f1f5c88f51b390fe21ec30282a10aa62f5a8d8ca0d035226c28d7c46f098d46b602b80faa357273c4e58991139a46a61ac83df1d8d422e4ed8bdd1445320e39d84870bae320a651c69d194534664f0908b13b9299668c8a470c4a29928d3c5a703462b5a8d2c55b0a72167a8d1cbd50c2146860f68346a33f10848cd519d9006225a8cdc80511314666263919789fa13fc29f84a8a32b104c01f519382862c528c8c01b0485463e00d8240a31b0ad401f4f29860a3ca2072c20501c942ee43b90ba80bf0c1402f50b18d7e42c2406c76d1b251c7e3928b208e371c7c38d480b901600f44064f29840a3ca28c5c73b1829039643b80e4a3131cd462450bb860a039202fc87700bd42c628790ba9adf11b46b74f3b8f563cea71ac5d71c6936a62b68da89b731d2c6dc49618e5625826d7c6bd1b5d41ce36090b09f5f1ff48394f6786fe3eba74bc45d1ecd04a60948e969bfb1ad46fe4e91855a3a42865c6d9219541f60c8907ca30f13f42ae850097572eac01f502380ae408a8c2c0170429460e42e8858a30318c42df517f893e17428bec37908220d1a8bdc3f516b945e60de832098bb0d4462e517783b2423a5fcc15317f1017602e8318a2eb32ac308517392f20eba8b8c85d08360d1a8b7c009011145b642785bea2d7002c07d4e2d8e9238b28b4c2f31651459e2e8849f22cb17dc2e651638c8e2dea559c4c1156545861c28320a2bf216c42c515d87d6423a8adc27b04f2083a8acc1910391455e2f685cca2ab016c194515384c61e3a8a8c085064d453e0f48346982f0f7c60b514d871217b40428d52859b10ec21f82930599452e3f688a9081622628a4c7271641451e0c78320a28b0bc419a5143812602c28a0c46f098144663519118a27f42bc3f4513d914a21c289dc411178944e639c8c2a974f216c3f98ba6a26f1f8c43e829d225144d60058088a26709e416651318c9244be1f7887ea25b07c43b5512b83920c82894c69d0ded3c860ad83731e41449e34f91258d96448e0ce8320a243063c0e4511f8d3a1cac624511d8f8e335a88dc8b9109144660c086caa22f043c21d51158bfa1dc2889c2f1062d3b7e76f8316a22318ac3148ade9adf12646b7510f801203ea886c3d3221718e443451098c6e120c2de50578582415a883c41b06912e8e1ee8ba2a20b1f546aa510390ce09e440d510186fe336287fc1bd064d2da61f68b68a1fb1d245cbc01306de2e5a87dc18b10a943e61df8866a1ef022c19350f587a210e22a6c54d0ab22062879c7c718f543c6290861095631d4c55850ef859210fa876c7c7173d43ae3a38c34a1d3015c30950e788e2131a872c8a310e1438e1a682250691438626384faa1bf0e1c2fb50dd81f20ed286dc62910c934e61eb8d390639436642b837f0691435e03c85f6a1ab189443250d388da12a2868c0f90c2d433e101823ca19b11b425250cb88da4212864c2f1165131163128c44a18f0f3c18b4ed385ea3b4a862c0d901ae014c053471f90ae1c7a057c375002602ba861c36b1911430642f8858a17f02142e64f7f89fe3dfc28050bd806e246c0f050bb8f42125c3c6856b08e942e61bc8322a16f0b94422505f90b6417a619c5dd18653bbe55b8eeea16b279c50b8c9b142140961a59025069142ce005808aa163098c3c950af919a261a856c41d04c2201444f88570f1d3c461498f10a1570adc217803b102142a635b86ea9c5f16ac71750a785fe21526ecc60d0c0a04ac0848dd8a14b17443718326a14716642f4868ea14307bc38c509f9c2a19cc33a8573021a2b8284ec4151135426e45288090826226284cc6b50d6e003a84bc8690cda10ea84aca2b142a32e44fe500f8bba403a849c085064542462cc88b30d313e367c68612a11f0bc41a88330a11b05643188674a1171f144ef5089935a27744e589cf12e22732843ca5b143e281a82bc2c715c13a6e035815b20ce415c0598e9b11a20062685c85510ca34c422f86330c5e342a842c5430949420e2f68088a10314ec291507f84da0a2a83ec28104c941ee2ec85bea0f3046c229507786aa3172649c38519253d4e2a68f52a0eb1ae442f8720a0e71ae442d8720a0e306240f14ad389121204569506f8b321d5427d506b96422584835506d834e41ae0d08ad4a0d30dfc2028cd8a0cf068c17a8318a0cb0dfc1a2506380d61d0a830c6b910023ea282fc7fd1131417645088989cc7004c731901309a9416e1e88866a0b3209c34a50498eae2dba3a1c7432091415e1e581ab063941561e990538c5621a2828c64d10fd413e31285bca09b1144226883f1169412e20780a0a09306a464488511645411e23d86a10d99411626888209737023c5cd5043895a330a820c591108540fe1608dc2a07b106c44c503b87de2b8281cc8a111352ec642e8bb0a06f1fbc3c650358d52231a819c611206315b43c6502f9006196c44f502d824a049c43f502b85520baa814c89f1052226a813c41b113d409615981fca04704f40505021839e0d3280fc2f710a9407645484111131406614e9018a037062c0c08314a0330a4421c4e878d663a1a80bc2fd202b16a442a50138a961612808c67b0a9a160a807c48717c6)) (q (ReplayFast.packedGroup 6 0x4d0e4ec89e317ca274a99fc6e10d6e196c205841b007a0f7444588bd267a13bc27587510ebe127434882010296066c12b802f02360c9c99f9343145627f45459177138d4d161788aeea68737549a0d2e314394cfe4e589cf13c226b41af8c9ca67b1b8435b800d094614ec29f86150ade0eb4261870b03353dce32d8f7316d61d943b191a30cb63e3424d83ad01e2184401785670366225c14588570442066a99dd333266a4ce6562886514364cde3178a2096d7216c5b54f738cb61c8c3088887081622f432d803b001a0f7423b85110a3e156c5ea84a51f1a17a42e683ad10b21a448f88a9b010a064c0a5828b05763dcc9995335952a2a445fe8a829ee73dcc511836708794cce4f089df17fa276a998c875116d4cbe29f84a2a65b14d475e532b96821842994c02f0a3236aa993c2b308594ab609e8057014d48de3939128a28b073c0fb81e9151a48dc8944ff593ca05fc0e78a7b1fea27fc0f48ed5142e40341e792ad19f93fd631785d906aa0bc457285bd0b8a45141988e9900d604bc7fa53258eb62de21f8c3f107e62ae2991c1c3070a0ca2990c7c50d4a1cb437a531f83ae4c763ed86f69e6f22cc79b531b85b24c662068454a62f0b943ab8240a34f2c8c57285c5234e16f298ac7b110dd4c4e7c68cab0c2d4c464248843054a09fc3ae82e6a61f169452a530d891e13ec29c8474a5434a84017530b836a46f25d6c59917594c263588753036e2c5a983c1bf0651100e4a48402a37f46fc21e53058e421c6c358876a81c31ac43a9871881bb03740704e0f86e2383a981cbd509f5495e3589256a603026c1ca52ff8846196444f52fd94ae28c42bf8f74a5f726f43a38a76a5f303dc01f505d8ff6417297bc01f04714bd649682cca5e7068c46052f1884600fa977c5d1016e1722976c67f0b914b9e1c192e6a5d71d6491552e985b208e2790c5df1e4148ae403922aa5cf108c972c09d06893ff63f98ffca5c70f3c21d4ab18d622ac2970c6bd161a1c8296fc37f253d4b768c99100960f15b40a38b06a5b70b7c13452d9881e103401f52d790021ffc01f52d59096210c14382e6a5a7244446e52d18fe622a444e52cf8a4248226a6cd4d075d4b361bd8cd8a5970dec94f4d3383f200fc4038d32a5930ef46e152c788b21432745ce8b0749404e26a901309b14b16120823f050a0baa961c37b23414b0601784a10b914afe35d800ea57b0c840458029039132161ba8c84a5771c640fc8baaa5730a1417452b78aba130295ac5eb0b994ace0de8324a56307e42108346a55f22f444b4c218bb23082956c40514594aae50d8a0513da292c83489b6a3f719548fd52a985b6211a953c7910f1a06641324fe38fbe3f8a952c38116e14a8e20a8898a5430204191529f83e2217c1a542ed807a00ec01780fd0a3e4a7417687b705154a7641f883105154a6e309861101e21464017529993063a4294bc37b06414a5694a899706b6264a94ac37306c227a2949c9a506e6289a7b6c6991eda1a3a89dc1f110be44ea948c3ab074e0bfc18083c9078e2b52947c1b70dd14a3652f928b8f9a296a77cc2c91df14a260da83209c031c64700871ca50f0de419051119e52275278fd1111e3e4a163e98f389e3f3b3c78f8864a2233c4c767887f16ae193455c911110c94a0e3fc803ea5032ca452e527f86f245e293ec25f007d49ee0a38657232949e652b92779a26297293acfbf137149ce04388f2a4e306e4193526f9672295a936c3df143949ae39087190ea21302934c8091131499e0fb81e90ed149965a18874a4c7196401f5261907a1a4a92fc3b5027e03f292ec7a910e9496e3eb8a5aa4b3021c19350c9a19227ba92bc75117554956679800ea4a7195c01f5251914221c2927c32118aa0c9a926c141007d492e438883110e949264dc874114b1491e2028346a48b26e4921c37114392f5e43e8b5717ad400613d9000a483095c1d7523f9132226c1588cf0a47b1fc401f523b80f2455a91cd237137e1cd453e52378e4e1d044e052358b4e16a455e5233875e0ec412d923181e200ba917c1ab164148b63aa87f5245712f438d52298d3a1c9c3645227836a003a912c37d21253d3e1b28f4ea4470a241935221913246341a6521f8a86174290eca9707d628a290dc9f303b229ca90cc2890651485e04083870645485635a800ea4272b343c75211805e483e28a8610a0b3209482c519390be0d2c38e91930e31483620e83af0562227a6a1c1471a85482e2e685d10bd21292904c7930f1a0ac413252038f1a480c3c8520790ae22443c652058fda36ac3c8889924071b04900c2af04c947fe144802ea3fb003428e8266a3f7146401780eb0c2547e626091f7801602828fac809113d46b609e91aca3e71a4c41b8690a3e3046c0bb51ef828e47828f6c74f0e3132462ee873f192147ae34f886710ca1f7c3658c0d022a09ec4658adf12e62ae4324864d0c7547a63a8871896b70f745ad51e781e20ed28f2c7d713bd463e3b0918ea3c70d844e551e1827e184a8dac1472369477e45990b6a3bb24344abc9570965476e21191d9884200fa8ebc1d903ba06b28eac3d1222f0b1c21c486b87a6445c4354f099e123292755ceab052d474e00d85f29fab182c302812d1fa947463fc8896a39f1d8442651cd882a46528e5c1470d2947266c789dea38f026400751c582da) (ReplayFast.packedGroup 6 0x4e765ea88ad959200fa382c03917aa1c1430893b50c7e0aa415b803d274a0f7423b939d109222b433253b5911a21b2382cbd505da185c30893b50e0a18fc23b83dd27394ece22293b2a76f01549bf470585660adc2098653112611dc39187051ee64ebe9d786c926772924623cbe514e11c1601c8c470e0a11dc39087590d76434c007802d00aa0724193933aa76b0aa415b93a508ee212439183dd111a0d0a9d9c4430d314ebe3648a82a74f28ec2ee8a4c988f129c255800b188d4e96275853f09551c1626f8469094d0bb617691ef007e1c149d293a7275d4e9635b86e127494ec60dc828aa75f1c141768cab0c2218fc8f7803f083a0f7423b935e8e0b0bb48f7803f0e0a1b845b3803f055e1adc0cd536195324d8454553ad8592288a9d5c173005d4ea64338a0d078a276a382c705274f1b049cb470580721c140068009262603ec9bf802b1ca74e1c252470585da00343828e530d6e1b849d093a5007e03dc0a386151956146413184a30f1e1d443ad8812a74b0acc9d1c25d03354e8620e939f883e00fa729c70505da11dc5ea8611028e00fc20e8e52a73b21fc9abca8515262ff454b4e538e460f7483983428e0b003400487050daa12a45ea802b1ca61842382c2ed26ae1b843828cab272e00fc0a393972737478401f5399a51a21f29cbc2b7055e1e3a9cac9c913ca0dac4e48a8d15de27fa9abc00d09522f549b5802b00124d5a9c9c8b310914e4687c8a2c8e0b1c149b5c147027e1852382c03f16ce0abc0cd42ed85da1c149b584ef007600247c6937f0b99017e02f89b11f3e28329c6d287010e06e4017537f823203ea9b5c03b05da00f49bf842f00124e3435b86e121824e442b2856d0f1a4daa9c8cd67007600f421786b7218200249b5cf8d01f600a4134936aa5b71da4933837f03364b6c11c538f9daa28529c6c03b05da003400484a5005603ec7c6538b836a066a9bfc70505da00f401d80090cb62b2c3088f8d0a2203ec0148119022e09a49bf938789de17329bfc00d094a1adc370937f22be4e1c3b4538994c227545c28a06a70f21640cd885d110e0894110845708494dfe35b875d0e9e4cc642c819b10ba0802382c2ed007a00ec00687050d6e4cc4288851f0ace156c2b284a309de1d443af875b26fe10ac43a938590161a3c2258690a6ff4dfc3479383910e21629c0c7c518694dfe43a92af268e4de29beca571d5a27529bdca4d0d4a292a9bcca951522271c4fe8a8b26ef1f149bac6a52311486e90d89bca55f217420892aea6634cc430853699daa281a9b0cb3115294d5e07d86169feb4d5c524470585da00ec004800d095200ac07d870498ab196c30a470597aa185a1a1c63f26b90bb601e87051f1a0eb417686b70dc21d743a7819b10b20d0c1004b5b8d9a20344ef81a913850bb67fa82ed0aca41cc39184770e0a31545ad8d949def1114220884898630e1c84942ed8e0a3fd47c6887518aa03c41d6800d00120f7423b87230c22144428f85670ab6129401784ef0eaa1d84618868f11660bb40ce81b91ee64d849b44c31805e11dc43a83dd0b9a3bdc20282e310c230c41454ef79172212415d82851b2a3bdc9ba8a91164e2a2a9bac87d267a20345138ac513bd3bde0428321069e3bdc9b9cb2714b53bde5138a751dee26929b7d33d10f94d867b9887d0d9a4cf653f87d714f931567c680f10076003432d8ac90a22156c25284ef09e61d8462a92e3914e1a3a62ac41b005e102c0bd85cd18aa43142bc81b906413fd6382800d26de1adc3ad875d0e9e128c016853f26e63fd4328856d10ea00f49b6840526b13fd6382936f26e600343ad84a30a7641cc29f802b0e9e1d7437086b7007a00241ee84770e4621d430a933d075a1f0c414819b26c208042028ff50d2a052c43e8a99145a27946ea92e29feb073c7fa9327a64e296a7faca991fea294a9b9c75b0cb61fe499e536f8e0a00342548bd5094e00ac016853f0eaa1d8483986110c7e194432d856d26dd4dc60ce887f0d9a2a129b7c03d00120f7443a936d080a4dbc4308c3126c14dbe7b9887f26d14db6173911aa6d721640cd834310c14da64e48a851f3e27929b0c03d00760c84193808b1eb60df42165327982229727b9ccad14fe1a9453e47059ee600ec9b086b70dc21c147c6849f09420eb40788859033600bc3849267264e0a2c16f87688e0b1c14998c65110ea202a382d3611ee621d438284ef09d64cc4405d34714c11c1637086b71ee60034251933d0a7641cc30a880b075a1c140cd53318d1e1a442259330a6c34d8428f936788ee4d329b2ca8f138a2a0410689e0a6c70b7c14553619ee611dc83986110c7e0f749afc72326bb21fc6ca534fa69e29da9adca95152244e4541535990c221629abc62f14e14d5619083270712022a9a9c6cb14b14d4634f86cca69f29c45fe8a74a69b296452f934b97fa29727b9c8751ee54d2652b8a430bb626729a3ca57267f2f945214f739ee61adc370933f1f1a127c25083ad01e2457c3b4819b005e4d06110828aa67f3dcc37086b70cb6106c01e803b267e2dac9a0875f0402066c1d68612a6831b8435b840b0836003400483dd09461da4015853b0a7e41cc30a83ad014e066c0e78225044e0c8404693470d2a052c4ea8a61154a4d029a3c5f101aa4d0c94a934705e20cc29a3c9eb13f627e44fb8cc513e5)))) (q (q (q (ReplayFast.packedGroup 6 0x11dc806544ba892468a6d4ca15138e27f4515835f07be36a2a24c61126e200ec65554478ff600faa22c2ed28722174814865d0cb6460ca21c6c3033200fc0cb87fb113220fc15c5441941a276c17993e7075150fe530900da01a203452c500d997e29348068a74987b0bb4a1c8ef1094a1d9c015853f0c2e2b247e1861101f600fc61e87fb05b621244428858a87b033c53091ab28773abc50354398eaa216c3f98ef1094a226444f802b005a185c41f865d0cb603ec004803f04d60ae4a1bc70110b150d61ef8a22a35746ac4ec5433a8661f343e38a86a8672a243eb8a8ea863222c2b7542fa6e6298a7f6c4171fd92bae20e8aeaa85b1b24542542b8eba1d842524e7b94be39ec43e54298e062162739ce7314b14d1654389c3268a27e29b9d37314b9509e36093c69ab3196c4018d58a84b1fb43c75423855e102401f542190c22e32a0fc0d1046e034aa0ec415007d506e1af8aeea83328c452b941794ba296c6628a5ea82b281c5309413968e2872a08ca0514a642ec4e953e3a7ba4f8aa07c3271eb6022aa02d405064d2c1e01d8b06a81b0dec192540b8daa457a83fc00920fd50262ef899ca80f15bc01f54058116500e1be8320a8030abc154828aa7ff0df419253fd9ca61b329fbc7030cc54f9e1e283bf139d4f1e02c800ea70b200c01f4da9942a27f45458a1f138d2cbe76a8a11141a394c6154b07807a10ba436c69b22be3dca37fc1bf05150bb617686ff10da2c1c36a9397165e12648f7938527e533c6678889310b133c694d825b0f1e22445c64b2f8dfe2c1c36a939710da0bb49f3814726c22cbc9f3814710da1bfc58386d5272e4fb46784b07960e47bc43693e71b524d8437f82ed278e47bc7788cf199e24f3a6d4c86d0dfe0bb415790dd1b514fce579800ea7cf0bb437f886d15e6434a583c86d0dfe2f543088b07279f1e441d686169b530adc55b800e90db1bfc43686d5272e0bb49e781471b514f860a3803ea79f1bfc43686d5272e4ece8f08eee9b974fb46e584a2a1a743c40074da99b5200fa777c6110a3e00fa436c86d05da1bfc86991ef26e24ecc005803f1f1a15b49db93871ddd4ece17686ff21a647bc9d993c78922003a9d9cef10c2e03ec0158029219a4822901cacb007d3bbe777920309494dc630886131de24edc9c3486d85da1bfc86991ef08ee00f415b9397115a2adc777869b10ae1ae428c800f09de13cc275923b0b9a4edc309863f10da19949b885cca713285c63c89e4a6e30aa415982b707ba1c8c9c4842727264ecc3b2937104714ef64fa836113414e26029807f05520abc159840d06964f84118839490db0aa415787230826223443693e1033a1b349b5ca0d150643e451150d397aa4dac456803f0c2236a42b690d3240700b49014dcb805a4822456c2b71b96480a37fc2ed0dfe22b49de91b4a70b003c9b0c03f0aca43428dacaf323ca1842456d3d9083a2bac20e93d915e6479445646ff90ea1bfc8da849927121b8417683dd001e316c9b0863f27e54d8637f93cf27124f649c293c70dc24a1c1ee93fb14c64d849f38d1927ee2a1c3e68a8ea7f71b5486053858dfe46d424c93890dc20bb41ee875d0e9e4fec00793fd0c7e316c9c253fda7b24f1e9e3842ea7f74e2437f875d279e4f6437083dd081a4fec31f928710fe285c01f86511da94fee17693cf081a09b437f91b509421b84308931323ca03bc01782e305154fe6531887d0e0a29745938a8b27ef2c9c7578a0ea7eb2a444fe8a8b1936271a8dad38927b246d4217803d19561bfc37083dd0c22185c31f93b7064e4fce43f93e3942e4f8c54c53f1a7e22a629c2c87f27094fc65298be514f54e5605f8238a16b283c85a89b0a70b285c4ff82f9272946d69e7840d236a4e1430851b5a36a202a9c2ccab0ab64fb427793849d4f3a9c4f24fc7888a3f1a9f7d3dd14c54fb629d846b09454fae50787cd14254fa650a8a99138e03944f153e790fa4f9650b93e39d5e27929c4d3cf27b21bfc37083dd08224c4c06d93b7064e4e24657ccaf13a9421e4f7908713714e9653b8a7314ea27cc9d289bca7c301f4145802ea7bb281c85d89d4a79f4f7431f93cf1bd54f7e03d8058a7bb4f649e793c708554f3e9e788930dfe4f6e36a8858a7b300ec655936a98830bcc62053d79daa285a9eac2f307722f6a9e7d3cf0c26184409f8cab27a700f421253cf8dfe4d7e36a91828dff1bfc176931301f2479430891ef07ba11dc9e7935ea7a322e44248762a79f107445651e588d6003a37fc8750dfd46c601e86649ca746c44e64705a3ca277237fc6ff0e0a0f7423b935f1ca54f369db9312a797137c9df53c98cfa19fc42453c7807a45d29dfc46909814cce02b80a0a60b2a443eb8a8aa2374f0488d46ff8e0a0bb4989813f277e196c44a888d0ca6224c5b393c1007e04fc9db82a910921bfc234849108da1c843b146ff801e11dc99988590b9a314c37f84ef0bee4f0c9825333a6664f147579334a78b28445068bfd14254f0e1c48322a78313ac29f859aa77f1c14729d313027e4edc308853b08d6394a9ddc83f0ec24eea9dec63f1bd54eee0e5828a9bd70f746f553b9a0c626929dac617273b03e400747058e0a4e722ebc5d714ad4e960ec8adc8e0b1c145ea83dd083a184423b935f8c7e4d7a382c705273b2f549b583dd08ee1c8c9ce83430c21) (ReplayFast.packedGroup 6 0xae410e828aa91b01f4a45c03f100a5226980800ea75f11dc2548bd5005600b430b8d970012482434d93aea90f0e1419154858366066aa41c03910264512a40d45716614ff601c8812a7ef201412a878ea347129c309861120be493402f876309de468c24d85cd27fa2a6c02a87890f0a003c0d99341033549363ac8d5d0d723bc4a26878d0c2e20049264cf790b633da82fc4a700be1dac3b284ef09be51fc24d82ed08ee1c8c9fb905f29021ae42e6885900fe021c38193baa0bf1ae46ae905f0cba22247d78d770f1d4fde253861300be1dac3b284ef28fe126c2e693fd00aa4fdc00754819daa283472986d0a8ff1ae46ae84a917aa00b43c9806124fa48229d4d3350d924ea2a3ec1ed068e0d341c19332a8f720240f78720a8f3227c9b68610a8e706fc190546f916e1a5409a8176a8cb2894a2894559ebe28a2a24d3e710cd510675789d8a85750cc43d53b1987a51229b6c5671955446e6ca8d899b3a4f12253d36700bf21d402f439594020fac4f3405f872a362402f8477094e018428c8bd51de250ac2778755223620b43c493ab28824db42e653ab82da42429b6c08700fe00bc9d8800ea237017c25380611de21d54277851928562f546c4936c894f0e546c4805f223650ac3b082e5005600b429d84a7289a185ca338d970b9a00246a093c923631e448d88264a237017c6a0805f28ca13ac27783951b12446c24d93710b9a519c28f86651166424479793aaa6031b0493e878ea23712a45ea802d0c221e343c886c104ca00f416e93930cc90e566c4805f072a50ac3b0802b005a14ec253944d0c2e519c0308d97001235043c882650b9a00f416d93c92235451607580f5277530261a683472602003a1cacd8900be51943aa839518124514030878526b14516604805f28ca1d5427584ef1b12451424d936da8e617328a2c03909522f5401686110caa4db2604c05f1a82017ca3287551b120e5427782ed0e46302424d85cd28ce147ca3c86c10f1651bc01f81ff005e0b5c15c4c0988ee12a45ea802b0c22185c3c68d970c7e1a6c0208cd118110e566c4805f28ca1d5427782ed0e46515424d85cd28ce0e54a3987c30f1220a43c2947b0c7e1954a3e807f228a003aa3eced510f6285a8a2c087228a00baa3dc49b0e46184ca2d8a9b00aa003c9b491458372066c0e78a1d228a28348948a0ea28b31ec8a28a84a8e711dc9fe865528e6510676a9440872b017ca3284ef1b120bb4a2a85cd28ce147c24d84eb26e2199491e947328f2215c360878b072a072c017929d0d323db405a80c5069151e63c7927d28d651dea36802ea8e7021c03f93bba77600baa33c611165e185aa32cef10ece1fac621545589522f54015802d0c22185c0a08d97235a00246a092090f22215c748834c9b13017c3f682ed1596519c2758d8911522274424865d1e7d510650689b11ca63afc5074d89a8ce1d8427584ef00be1fb46c488570f1a1e3c28c8bd50b9a4ff44428849054a470a9fec613153601549ddce71001d3626176805f205219743f6889928ce1d846c4945509de36a439188590d361b04a37947327fa126c2e6802f276e4eec3c58616a7fb11dc5ea87910c2e091406d8caf288251949fe5473a8e651d6a3485cca8e712a45ea802d0c2e0724a38d3b7064d51be01584a90b9a51b603e800ea8d7095401f545585da017c42e90290cba1fb444c901d28ce13bc3b08acb10b21b041ca94550936173401793b70c2e51a43c593baa8d301fc007545597aa00fc3c88617055a46b41a64395805612a42e68083010e01f41ca9454a8cf0bb402f8d890fda3bc425284a7289a1d9c3c687910c2e3f0c015802d0ca6215c1228e9101b646b49db9205069a173445485f7278632bc503946587520eac9f38a2b07be27f26c4c7550d72417c7788d88a8bf4c9c5315455868e003c0f9803ea8970fd44f64c09950a285c54689c913fe294c17c81d906be215436685a7181244a419881a111864d762ab83f0987b4c4c2e68b2f82824eda02fc875187a1c8ca25805f165e13ac3aa84770caa19446ca863f26ba22cc5d0cf3f17414d76a2f935c965f30f4a25805f05da11dc252802b005a2cbc31f872328a9518e3fb82dd27252cbe3288cab0caa18fc59787670c2e365c01f800905b607b413582b90f86517643d8a62965f217c30b91ad007e1c160fc834c80bf512c31f8c3d05da11dc391945d09d61d543b094550c7e11dca31946500be519c9128b2e80bf3dcc02f8704a8cf2cbc64c800f1b0a0d140c78325010e365c9894705a6ba21ec99e870506f22034806546588ee3652a31c4a917aa185c015802d1b2e46b40a080090cca00f42b681fd26da0d141bc8b2ea8bb18fc23b87231de212946ca802b0c2e46b4a31875728b9518e39194550ece217ca1b834ca8c3364c52c545fa01a2034a28545d90f6364c99e54559b2a51549ae5457942a0fd44fe5455a8aa0fd4a2b545b89de13ac3475457a8ae2832a2ad45513e9516617c83f519aa2b1c7ed8ecf16ae0f246958ae0a8af363c50854559b1e27e2a29c1ff04d60ae2a28ca0d07ca288aa27c9c1141e3ca44ee544d9de21842a22ca1507ca28aa806ca1107ca289a61ecc1d187a13bc27592e3288a1d84176900d1152512c57687fb28730b7442452e38ca64b8a806d4390e46512c32e8da9201a4c4c9db85cca01b)) (q (ReplayFast.packedGroup 6 0x31e6a2e8c79273239e41f293ea9cf339e45144c79942e27949f38c78a98b520c9db54c380be1b548608201116e52d402f86e10daa0bb43b484a7094252dca5c859d2986171c2f5946f0d0200fca32860f023a00bc12a82d3051551be45b86130d2a045ca3754c38b9a1a648f880c500f202d41a29267001d52d6100805f0ea252d43af86e1250e4fbaa60ca9918d227f2253d3ed0946372c3c6879328ca00ac00484a70076204aa5fccd1297b4e4450b54bba56a0e4a97bc37f007e07b47b382d901364bdaa5cd4b70caa520c30954b78a3e194430854b594c64e64a55ca1d293f0f94503420190ea0802a45ca8916522a3aa04c6130c2e196c6555395808612c42578abca683282c53989d922d229d28bad409148513ce1d483a50532093a100c2ed0402197402f84f319ee00e437086d51f86184c29d80eb01ea4514017800f0f12066c9a09330a0ff43e450e44f38cba00ec8ba420180be1b8436a82ed09e6128410086530c2641fc565948b007e03bc9fb802ea0ff194c30893b7285a22ac6bbc327198b298461fc86712674f9c4ea83cf140108863f6889c8403017c279849f09421b8436a82ed04022b2c11094ab10b6318c3b48933198a00fc40293f728fe0b643c7802f0b9a35dc0778c3e998b0bb402f86d50dc213cc24f8201044252ac42e8c6310b61da44998acb014e3314309888f291133169db80fb0b9a045ca5a85f692672b2c45e948b007e20149fb947f0f1e227474885cd1266183c61fc5f7187e4e5402c422189e6080456593c100be1b8436a87ed26021e3ca5582210c262214424931105c60b7413242218fda4c0453593af1b65080602f84f3093e128437082ed26264edc2e6820127b6216c3b485f7198a0e2c1108611110a34b401782df089d08863b486e105da32ac01e8221005e03ec16f907e84431b8436a8117293e08842264cc5864e331453054b58716033c11a844c998b528ca248a111406283c6628a128403017c279849f0eba008498993b70b9a1b8436a82ed0402196c2fb93c110b22174442888f255a2124a5b8f3f296952de6d982d7007d52d608b832729670e340674201893e1d74010874f26264edc2e686e10daa1844a3c8cab285a217401e88a9255a08042fb949f02f6033c1a78f7b940e27bc50e83df210d13ce7bd865300be1b8436a86110c264fb49db84ef09e613ac3af945b0d2222ac08b8177235a035442c885d064e0e32a58ca0724da27baa0fc1f30699502e53a8add14e53dee02f86d505da502c7bd8acb274a1d7c24e94ab10ba318ca0f8885111e183c980878f001e00fc9fb82a5005e529c83c80591b4605bc22954af80f60c9aa0fc6d515964e9424e8613283e220ca56d30114d64ebc01754aba7b6017aa54c3c513a9529e6d494a1a942528c31794a5a826281aa51ca0b21f22882a50ca1b21f22812a4dca570c5e290aa0fcacb05da523444e4c6398c618429d2d3ed2357519401f4f7b85da017c7bd91ab153e1c8ca0586e10daa216442e941f09de13cc3af9379274a219ca4d8cab0cb6184c9db8327140e4df41e289d2a93f32ac01e802901de09a40cd91e4a9372174308861728ce18fc44292ad064e526c0a586750c5e281475789d2a93711440688390a83f4fb43b486110c2e196c442803f05b2113c229838b19d146aea0588bd285a1b8436a885910ba46ac27784f30ebe507c9bc542d99564db432d889ca83f185ca3380db255a0c9c1c680d5170946ae9f684a30be229843b486110c2e519c0158f8b01b646b4193941f17093dee02f86e10daa1d6c3a7875d27da128c2f880210c22185ca33802b0a7e196c06d803f235a1fec42c885d110a212416e817b064e03446d48b85995e281c8d58b8526fa3dea969d2d303593dee7bd89eca75b170408985bca49b4eb44df51b1807e36bc007405f90ea017a8d1c053001d3dee1ef8a1a9b130be44f74d5987260c8a3c2cd8926ad12a63178a72894f03ec93e856d0c29017e254805f0caa513430984ef09d63dea02fc05f094e12a46ac82ed08ee1c8c8d1863f0ca249343b18765007e13bca1688570d82003ca4d849b0b9a519c03e87850f1600bc16982b903da46c2a4dc63f08ee2f5430b947d236150b601f847728ca2f5401f85cd285a51fea32851926021e3c12a9476a8cb1e341588792a49b129c25491a30ca2017ca3f924d0ed613bc24d803f284f1ae440093010f1e0954a3b85cca34718449b88bd4a0bf0d541b689929db7283456389f49ab3194ca2686110c2613bc2758bd50d2204d49b844a9894e017c17684770e46417c926876309de468c31f8d590952126ca4d803b0072051409d81411026519400794271db6215c87191b09db7298445a863f0f1e09fc22985cd00fe3b6aa13c039005e099403e94270f1d519624d863f08ee1b04738878f005e3a4453085cd10b2021c43090651db73b6c43f9465171e527656289cca937017c253905f249a1d8c27791a31ab212a4332851f2933519c2e651b1a3623b6ca4bd4950f9a27ec6348a12a92b283c63489f6a92306cc11c542d8f8646c643d8edb950a3b6ca1644a989522f54015802d0c2e01846cb80091b1a46c2a46c805007d4ebe9fb803e9ab31c8c02f84a720be49343b184ef09be13ac6ac91a30cba4ebc24d85cd291a5244017549383ce066aa48c2ed007e20141698255291f) (ReplayFast.packedGroup 6 0x54046ca521d8c7e11b400582ed0dc2126424b90c1005e546ca0783af04a600fc328921d27e1546ea8089e515324fc43288867007e0f3c9338a2ca43b21fc8d58c2d2439540631f9500a4cf094c93354ed80be11ac2368c952a1e1d3ca76551994462e644fa551783da0ae2a47c253291d2ab6556951586b60d7c4d9551380be11ac2368c952a1d54262af856d109146ae5138b9913f140ce3a7950e992b018481991aa8947183c64a405f8946017c1768cf32a115446a8294d6a8c3079c15c46d593821f5c4e144a389461b54a1cc4770e465182920c7fb115250e26aec2f117b51b5602f8d5d09460bb436a92412a1a543e31f870314c5543630886130a7648c29d1c9f907d6289a36ac05f0daa357437082ed281203dca8686110cb633f49d1550da81203c429d94ea9abb017c8da8e4f2769128e02f82ed09463574830950904c6542e01f80f7076d542602f82ed2a0f4fcc9da95058c1e0ec2251c4a329db1c8c23b94ecaa071af442c54f78ad215b43904e5b8d7a396c9d144a380be1b5437084a32626128407c80f1005e2164384800f29b7095c0cd44a38ea2017c36a874f0dc2128c9f6852b21a201848af887510b21c2439185f929b6151c00794f70335540652e8c2d14bd53fe7df89aea9fb087415c54fb958a28a290ed21d13f5358e4598d62a9f328941f589f6a9ef09145308a5d14be53dc3e38a62a9ef219c432811510361dcc3ba82790d562362a5cd4b9149d53d69b994f3943a0fac4f754f184ae00ba877ca8f144e43bc4e154ef84c60eda67cccf9064d4dbe4fa8a2307d64dbaa76ca5d1b1e2962a75d241005d53a619380cb0641539e3178a4ca9cb418401f54e3a67a21eaa70c63f0e05537e89b8ae0a23f292c4db8a4d223e27b2a6eca1d14ba2e6461689faa9b72164384800f27474e8c01f54d98fda4ca2a6bc78d28ca204aa6ad45126dd362e01e8d8aa9a707e41a354d1a8ce4c4c655803b276d533e4b889caa99b289c4fc8a8712e2270a2ebca310bae290aa65c4a914955326a4d8a60a9732a543178a76895312a454554b582d20e42941c7fb2505513e4998868a74b21945304201813a00fa02fc87500bd04ee5c78e7910f502fe85d8c7b139d017e100805f0e4604ec05f874f0eba4e945318a5d216a296c59393f987ea27ba703ca111386381c4fc53a58402017c05f874f0eba04ec37093f9274a298c92dca5d24b636c29fcc7230eb61d3c3ae85f90dc252e4531866914ba4fe4a2787d71832304443d829d0aaa52d2a5cc669250e52e45314f459e8a2672a5cca5d2666306460887d7164e0a749e684b110f652d60998102a79b280c1f28a18a667283c51290f915154c9e14e8102a5b717ac85f470390f6496c52e40bf8e0604ec100805f017e4b6a98dca0f1d5e277296dd2db0dc24fbc9e6832682cb36740b28a10a5b71d4ca5c523d958e27ba05fc2010e0604ec02f86e10daa52d491e87532992532c1bf9327279a173499988b50bee02ec04d80bf26364b6c00753338bd64ccc989532780be0bb4100813b247a1d4ca658a630e4641940e79326a997298ca198db0a9934fb4531932ba8664caaa63ca1321762782a62ca112176277a91ec05f0dc2080409d923ca7c7015c007523da47a4a1c9f14e819d02285aa61ca15141618bc50254bf941e0f94512470382761c0aa5cca6328ff50cca35c9ef158e281aa13c145284d48f652f923d2723285c9c88a98a84f04f430a53e994be48f652e87c71b611c0e01d8cab00c105966168a128277059402f86d5040204ec3a7935882cb017c36a81652066080409d86e10e064fa491e878f2602509ca5c54298d0a114a9f4d033247a4fa2a13ca6b28d636ca9f4d03326021e3c01f800f28fe0a9412a85cd279236cc6e5c0ef0c251c0e02f86d502ca40cc250820102761d7437087032782372c9d2d28726d1372e38188b91b964c443c74dcb8f86298c6d8ca1d18f6281a381c6550c26451409a8829094f20ac34a416580be04ec3ad86d527da372c3c687930fde018493e413b8402017c37086d502ca36c43a887531aba4e94250859d094e04ec42c94270e06199498093e90c25509e6ae859d094e2164381930127d2184c01f942725ee51fc340811d005d4fee63489caa7d329ac01792f7007d425e62d800e8277017c36a86e1040205946d887531aba0bb43a893a5094216742539097116a50a401c91450275425e32a861328524512253d24f27d2425c25393faa12f375476a8a0b139a285c4f38a01297e0f3c1f59096a74b4fb403093a4a97319943095483a09a08cc229546f81061732a2ec08325694fee45b946f0bd61a3a819c51f20654bde12a926785aa0a2a703c2f906be381a09dcd7b08a604ec3094db180be08040b286d526b131e6a4b887a894f18fca5f41658402017c37086d505da52d46d88769094e31e41bf84a124ce22d4826844f05b20b7c0178d2d02ca3e3401f52678ed252dca5c92f7001e499c93e819a9b634fec02f4c79a98652d4100805f0dc21b541768769094e4a5c2508c790b8e36c4a2e86652063147c818545d807600e409d81450282204c02c811d277536c630986110a3e520c2fb8383007e07b41a28057001e36c49804c798b9a016ca33851f298a184c31f8c79142a28ac5c78a9898f331e49f5939910f639e41f2836713994fae4f283671459))) (q (q (ReplayFast.packedGroup 6 0x2b82abbc9c528362a22a40c2f90d665564375878f0f1a07140de82450a320eac007802f01b601ec02c8323011e0d3c70153f5958e21f443d89af13f63ac44338865103215341e485351bed2cae5078a131362279caba87cd231221445955375a8664fd488894332ad62b1c4fc89f70d4a55dc4335111941e26c4508937513cd334eac1932b067e55cc39185f90ed2070ca3f86b30dd63e1cabd911119a62a2ca408a9499a743e467583851cf2334a888ca151406283c50989e7140a1f345f2881910fa444443d4b2b941e26c44f387cd231207648828fdb10f61a9c37d85551655560e530932b286956069958a06aaff2754abeceaf14c155e64e9835513d944462ba83fd07f6040a19fca632ae64444abc87970d661bac99593590d6607143cb81bd24121464017852114d6003c42c807b00b20cfc191557b810e174226ac8cd12da1352888d32b0eba281c88889b89db30dac1ba899089af075c76c44d589aa135c2998584aaf355e4531415582aa2b82abcca612656296c5038a5d164e219c35287d72aef0e6c3b9557593620d7c4f355738dba017a85acfe317d5381e85a8e0713be27744e58c9b1359381e7038f291381381e70387d7158e3ca44d7532b9b364cacab8cf872adf03c4a17d42f0c2d55b630a942f8f060ed2995d42f1b36298cab687bd0a7a4caaab6c283075e555c531556ba86621f2ab4cac51439559e14183aea85f366c3cb87b901e250bc1d85565889e114c0b78390aac728fc9c1ca2f0c5e28d29b0d36115e54d1602f86eb270606f40e2875b1b3654bc07c80f1159200bc007851526894e0e02f86eb0eba366c4bc95632705554e3fd82dd05714e0eaa99383075d558e3ae89791b3606ec86e8ac92a6f4e841d74ac9aa6e2b22ab0ccb5007d474632d91d0aabf1fe44245553876a0ebc078841d08164e8401782e70ff2162c424554392f21e3aa88c409080e00faa70d401007d4f8620c95429b3721d46cd5345898a11d2818d34513bd366e02f94e11b361acc9f09559001e40c457953e18d6641cc13195530a32147c3c781bb005e204c078939729dd40c68189511272e4f82a88d0312a21556629084750f1a15aca6b5553a0e6098c0cd851f0f1e0ad44094d9ba9c2554c54c95590d6a1adc0078a8d15261a946cd850321a155661cb955913ca017c39186eb038627245498a8d152e1f14352886510ce366c3b98eb10dee04542988eaaaab32a4c5468a970f8a1a94391886510ce3d946cd8773022a14c44708925052e2b72aa9d4e12abe5384aac955300be1baca709433191606f4a9981c5241f483c3095553a9c2554caafd4332132322ca995553a9c250ccaac8c8b2aa55556aae8770aaa75554aaf9553036e54cc1d8920f81e200bc907800eaabf555402f81c10dd555762818610aaab5384aab95552ab754cc84c55598c7e50aaaaad4e12aaa555ea198c8aaaab45ccaa950838ba2420c2e44ac19582003aaa9c05f0dd5554667e94daaa9f1a5427a8692aa9b0e1c950554b9f5200faa70d4e12a9603dc5c6886108320ec2aa5c6b31f52552681b803e9f531fc47d45547a72e341a81bc51f206d5386a708a62aa77101c90e54e1a9c254eaaa2d53110f5550e20b803eaa8317242e880850bed54fe00480f900fe54bc0e28326aa7b239449382ceaa7718442818a6314b6297435287d7164e1de41ee8245075d54e61568344aa6f146c00755358a3600faa99c0f9076150fea1f8a60aa631f5c52e543fa99250faa97c3b1076a0abc133552d9e5e00baa95c3dd26e554a684c8858aa4f145400751779516271c51589fd22ee278aa92c591007d50be1ee942eaa4700fc07b8618aa431fec44e551f93de281c50e83df188227526cfcd9f1d0152ce01094b29e6b3cd4017551da0522274a8dc85d0f86544e4dc8a5b14ba27bc0ec8b4aaa1f291c2bf8a2eaa0326dc0ec89eca9db1fb455b54e78d4a1be2a41c1e7290950fe50e8bdd13a950f60df9160a86b281ca07ceaf13a94f064f9862f13d94ee6a738a74a39347246c78e57138549a61d782a5089d499e51d89c313be4ee45265261a4ce00ba90ec2dd08a507fe4dc8a5b193627ba02fc05f08d607fc3085033a4c21a420ffc87503fd0bb61af89ec83ff017c236846b192a40cc0ff82eca237216c93442ed8ca6503c9b34227a99221920ffd0330ca6196c9e0805f08d6018401f800d08da325490e800b0c2e365c014826b022e519c17684770e4649040ff822709221d54a1f42278ff6446c16d82b9043a089411381ed06524ab4a1e511ba2be1d9a5c2d435141907fe3fd846d001a1b8424984990e9e1d745c28899107e0ae48c181fe970b00842f880db10ba0c9c9568da9071a035c5c2503380be11ac30b921d08da3254a3380610c7e0bb423b8723206653b488d93351b2a219c43f8cbf1b1e514288dc00b1b2e045c014863f001a11dc88d81c926ae54040b283790651446e391911b116a520a88dc63f0ca200fc16c844d06fe446a690c85f1a4140ce31f90332a1e298c6ba8164aa03531c61694c4a3171f1c8c5543993a606a44db521d90ea017c235846d192a4874329940f28724d9aa3dc85b28f550e602f846b08da325490e865300c2196c01f846905da1feca1c885b0e420ab41d75439a872503e24c880aa43b017c235846d192a185c078806129da544c3918477243a) (ReplayFast.packedGroup 6 0x41cc52855b99fae258477f932996f637dc43f5073948e21ec3e187e11fae258443f83dd2b6a2814adc802b005a1e6c28c932920e61afca8355b9948e21ec3f08fd712c221fcada8a052b6f0f7491955b59dfe37daad5d5870d3a018c05f83030ece21ec3f095912b561e6cad9c5190b2a1512ad8c3c91bed56b602a8326ab57298443f83dd1fae25845f29233141637dc72ac6391ca9561e18180bf0ece16640e980630e4656ac32a86512b0e56b2ad7cd3d2a5956b643d887f0f860f7450e803f11660b748e08452ab0f290c4b09586ab5702fc181876700c656ac2cc81d310f61f0c4768a1cab571c8c5c792430b32074cad58a51140a3f5c4b0887b16f621fc3e183dd07de2ae456f81011a7a00bc73883b104b603e4ad155ab92c21c8c2cc81d32b0f10c4921869d16f621fcad58e1f2b0d56ae7eb903a80c70c0cad38062ab53056c2f2867b0a6648a2ad3c79910e9018e0318a5aab371abc43e8293053a083a416c59903a622cc47687c3105a1fbc3f8887d007e0f740b6845283a71e6c02f959e80c726e40e99593017e1d9c52189610e4613240318a5693131afc4c44063a4861a74323864900c6566c47455a18c8e192455c8adf203f18d41e9886883a702fc3b395930d3a0c0cac8901f060a074c530524383ae1f8c8944e1f87ba51141d78cf30762096c0e48a9b064d074e2cc959f14863f5c39191370cd218fc2fc95a110fa2d5c3e18103205a23b4921863f11da25842fc8e1f03a62872476c59911661be43ce8f2e8df300bc0b9954e83a72584391869d0992443421e843b15be2fac1df895903a638dc42a88ed000612cc37c82070d95569612d8e712b472b64007559f8f3643d27ebcfd72451407e53087232b3e17e433495a116ae13244ea869d17fe25840d4910b0d9a2b7c5f588dd090225640e98e37203e231aad0c69d226e21e40998fe19fc21bd2acfc69d1f3e274aacec13f007d43d628c854485870b0c87a510b87ae442aacdc95b03a556660138adf12da2ae42c1902d0cf1565e2f485c8ab231c8c23b86c88cef2b7c2c1863502b219da87dc28122b140ee886903a86070c0c52e40638c92018a70fcaef03b20bec70f41d3800a074c25986f89c3f0cdc098959086070c0c52d4b5b97a60f74a5f83b101e22c163d7887488cb15447e4430396b602fc7b9876709921c8c3eb9593060621ec2328bd313661f5c91b8c19164e2fd42aa83ed026600dc474891b12b6078423190fa88cb271c1cfcc2b101a21944338c19226e2c9c13d8537022a3d8a181cc6b060a3dcc26485f91822306459381330aaa074c0ec81d70fae3d54474839f123e256c63d8463060621521cfc1330aaa07640eb803711d225244ad83ff08c60e7c42a4303860600941268b0e88c7155423284b2873f0c041cf8e1f08c62c12181c92f0605564e05f8a58ab1f22cc5d6c17517592d6e05f8f7316b6563653f89df1f3e270a5adcb5b14b5561609a8c8b822e05da5adcb5b17a61f5c5ad80bf0ece1c8c43d863f191621c4309883100be3ca62e48ef58ba217b42bc4c8b98222c9c14e87d710f630642aa8dd51ee617e452c8c8b135a273c4e98f5519363bd41f28c01125e3a6442a83038606000c285877099170a7409985551f123e7c4d989b711ca00dc1f58c0117d6246c036906703c12d6e05f87232b0a10c45ad8a8b15062a444e3930513c621ec91b81d703b23ca460c4b5bab0a10c405f87670e46563452e8f732b1e322c19585b11ee613243eb959316b630ac4328867161214dc13d81151dfa3a5aacacf8916b630ac43288670a6e04541848d0b1d79564e3eb89bf13b621ec60c931f1e532c9c2aa81331e522e52ac6d58d14b956460318102ab1b3dccac6958f938227747cf8a7cab1b1f5c6458f7314b22d6c615886510ce50e43b985b3048a2154184839d139a381e20283ae9917381c64589c113ba3c5c53e4c8b9ee61f5c6458d4cab1726fc62489f4ab0b02fc7b995852b132a0c4e395879f3e278aac2ca5d017e560c3eb887b0c7e2964aaed55d1611560e4ee8ac51449560696c8348aaef0dd44d255598b2e00baa3fca030bba28126cdc37106e6263a09dc07f0ba102fe531813b08c251fc09d80bf1b360de419086df10e93f862aa8102817f3f8409d80bf1b3621c4458875f28661c8ca15863f292f1844281925b0ee21a9451c8a89182a29ca92dca8f14ea382c40c4d9b9b36496a05fcfe11b3604ec39194972866531c40d80bf13620b24500549790e222c49b4548194262b1c4fd547f9fc251fc6cdc13b1b362d0c0788fe10f3e55ac9bac3dd07613f8609d846102761ea46cd8bd324b504ee09d8a62965718e431b8bea8b9f17b42e7413bab062cac09d833f83864a5a09dd5812b062cac19f813b0ed139e604d800e959f175454f85cf13ad04ee2648fe114c21accab98acf0f8639e4aac86eb0f1a07140de8519005e4cac007813b00f642e2995c879273139e636f90f9250e39e2567c72310fa21ec1fb83f9159d3f86ab58a6128560fe41fb943309921c8c567ca5f10ca20642a685350cd62b3c7f04cd39b9600ba595d58326560cfcab9872319a613243af937516554fd60408328a6eb4dd49fa8a8b152a38f44fe53f5a7ea525c2ac8879290227ec3e689f6a9031f0c17c8ecf29023e1c43281012af655dc3e687d51382292c1af86371fb6)) (q (ReplayFast.packedGroup 6 0x1d84a288e511472292c50785dd1d9e21ec43f83dd054252fc1fc9563095229cc84f8868a8a3292443f83dd28a2558c6234e51a0760e7cad28b7b1ca23f5c43f8729148e2814adbcecf2b693946ad2903b073e018c43f83dd2ac61ca47288a04ab4b40ec1cf80630ec2280cac38b8f10fe28641ee956385ca558a0e9c59703a5561e5178be51469558e1c294df9166113a81dc0bf14b2296c81d91a78e52290a81dc063073e1d84517869d102e1c8cac8913716f621fc1ee92332076175c826d5632b0e28d2714c487234d30162e285bd00da3012213c79d1c510e7e05f8063040a1c8c2138f73073e29f499e8a7f1506304460c8b27053a15547aa813311d2247c48c8773031207841fa829704ea219a1cfc427017e3dcc03182050e460e7c5458a91260a09ce6088c19164e0a742aa8f55026623a448f89190ee606240f083f5052e09cc365439f873e109c8268062a3d7277c1e28a10a09b1c8c3b08a5d0b6218fcaae87d70fba47ac51c439f884e02fc39185f9073e29f453f8a831492304460c8b27053a15540998be502050e7e21380bf1ee6018c3b08723271e413452e8be3073e28e2826ca4b073e2932809cadf11a225a400a9012884f18fc0318761017e109c41888331a7a4134ad28a8314925164623504d884e34f44198831209a18fc05f80630ec21c8ca6f95a58c261844acfc1191de21742a6fc1010c7e5164a6f557990ca3abca6154dfa71e55e44338865078e558ca6f8a730e52291aa6fc6470c9218bc31994df1495109e213904d0c7e4b3c30986110a3200bc07580ef001e4df6360903726f955e65018a050e52283a967c00d0d7e4b3aa2cc68f0d2a05c42fa53d1801e4df601f87f126014bde4598b34884f02fc2138a58985f1afc2908475185e36aa213c63f084e017c03186132b6e01542e84eef94162f9c4ec4427a09a18fc2138a61017e018c3b090f105c200a401692f72b3e003c309861101b646b407a851f1a823bbc2cd93d11ece281c9be8a5b2af227b47eb9458ab3f0b84acf52f7a1e2018c17081bf2b4a184c07a8eef04aa0a2a213d04d00c60b84014863f0e4656e430994b7235a03d401f8d4104aa1e3c34d8857084e4bdc0ce86ca884f0a2c10e823105720d2c21355b98c7e56de87882e12b4b003cacfc1b304b20a2aac9c38b02ea115aab7c8b302da2cd2826c63f209a34f4078956ca93b2a0c9c7ca8b147e1ca4528538787ba0eda9bfc6bf0a4240dc7d49522a3cf479c017504d8c7e018c94d82e104b62b6414590dd0366003a81dc5972b3d38a6170825b0dfd309e07b83b096b70fb481d4677804e2b7c4b68ab90b06309a181c1fd0689018eac983032b4e02fc3b3830300c619dc41888331a7a2d6c70f8ed51c5255bc5074e29817e1d9c70f8ed50d3a55bc4e68f9f1361387eabd8087270d2d6e2f486990236173233bcb5b017e1d9c181806320664dfc33b8e1f1daa38a45074e1f80be173c43d87c310fe0f749199495297e0de48268dbd1b6a41ca33bc723017e205c3b3830300c640cc5ad805f26fe19dc4e389bd1c3e3b544d88e2990fe0f74adb4e1f8992173c4c785e5199e3f5c89b8b7b2b3209bcabd802e8cef1c8c05f88170ece0c0c031903316b6017c9bf8e1f1daa205c81986770862132443f83dd2b4a56dc72989cd271e0dac9218fd712c2527469880a911c238a446e55b7a06648caad2d2331415387e391805f0cee13242e78723248621fc1ee92331c3e515c943819d1641387e43f83dd24662dec7eb89611c3e52764b08fd716f656e44ca85e5199e566270fc3dd2466282c6348df713e604041bc9287005e326414081b92b4519de2648677138e26f44d9949d131e173c56289ac8cef132470f8ed51baa21ec3f087e30cee28844e78a2b035234c47ec8f652b32238446e85e51c5324b446980171c5119de43f83dd07de2ae447289670cee48cc50a46779fae258456f867707a6276443481a902260c7270fc4c90b9e2dec43f83dd1c3e48cc7eb89612b4a2884ada8a00ab4b2e3c5058995293b315c2f2887b0c6a18cc3f087e320b656629bfc05f017e565c3b34b5b817e1d9c181806320662d6c52d50338f3614642ca8ba1893615125adc30300c618fc5ad879d0c262a6c34e95910ba12d6e4dc805f0d3a02fc3b3830300c618fc5ad87230bf2490c5d0843120664dfc43c86f5189229844b08fd70aaa04cc01b894907fe56d4081537fa6fe3b5462889cca6ff21f43e1937ea06740cc3e195b710f92e86391924300be02fc3b3830300c618fc5ad84c9102e2e845158a2112c23f5c32386491572239456f89671a6218d42c189cf10d2173c08689970bca19ea5d0c05f017e1d9c18180630c7e2d6c5d0949d10f236c2a4ec87d0f864dfc76a949d271d4dfe31f90738c2643c409d85d1228a4dfa5d0c3032b6e0c0c31f887d0f862e82819c63f17432bccad2929a96b717a430990a3206652dc8788831105222cc08b813500be05dc98085cb105b01e40074063860602fc3b3806320e620b45ad887e905b20b43cd85190b2a017c2a2482d9516292cadd8a25105a2f94539482d916620b45d08835104621fc8e08be0974322cc2cc882d0caa19445d055bb971e56ac50750738606569c839454b8a961bd2ad5d5b710fd561e33a8673205a23944b38bff0b0541ce05f8a591372561c03183032b56) (ReplayFast.packedGroup 6 0x56cc2fb4313846e017c189957b00be018c8ac802d0a32576cae85159805e1fb40df8e7122b20c9c03f8d87001d456642b878d064e1484a344313846e1d9c819831320e7387c017431380c608dc3b3805f0fda516481987ed0ba22b2c09d907328ce197429093d0846f018c1898831106a34f43ce823722b20e1405f8b34a2b31fb4ad695af224207240c991590f2a147c01f84132aa556bead695af2baf22648e89194ab5f0c9c08c90791126184a11bc06324a208dc18988310f361e7469e95af2bbd56ce04093c2ab5f03c49198fef25ea224c94d4841a3a2476a189c23700c61fb418988a92b5a4df4420876105ca2124ad7802b1596166aad7c7ed115256b4af092052bae05e459a5205a9b2481401755ad882a52be32e889c9083018c18988412bc200a496781c921ef52bc00748418626017c3b395b300c622a43f695af1082163caf195e7005e1fb442b878f27ee0a04ad690f6abcf22a495195e5a32a2262af1c38708ae113c0b49194abc3102c8a5923310ae14646314313846e018c92883132bbf2984a6494a4abbb36ec7bd55d78fda39c40df95dd206e1e349fb95d6abbb0e2435f88330649575e290800f2b5b56b4ad1c03f0cba184a9e7c89310ba575a189c0630fda568c015802901e248cc8f38fef083e4f3c13193610625568e03195db084e568aaedc05f0fda536401788570a3243d49e7883d1131568e02f80630fda1d9cad9802f28b339c4ad152f5a3a24e7a902c8570a324812476c9e91402287c4d9483380ee003a11bc0630fda194c45381d3113a225c42b8833206e4e5c3c795db081623b483e8767064208dc97a4833906634f4a2c954f022e184aaedc8a70fda194caecc89710ba215c44e9207272e1e3c29095d78c2645141d68424abab020c8ab50158d3a4052ae4c7d122520a4440d55a384b65724ad155d380ca2b4a80ad5cd05ee40529c4ca1707724e22ae8d4670ba1573e4298e6aab9b1a745908ad30d9117964ec85e51321572e4e6836d1329572612d90dcab8f0ab40ca8202ab8b17b42e455c383d208e24abc95717d5570645d8870ab7f144428a84c6ab7b17bc1c4808102e2354aaddc87527860204566498393064a6a685c8670612342a031c06314c556e6433910d10aa0f4446e81852b6f24440d6544590ce219413d86391f8a51145f555b5861a1b32ad5cc4f151556967af8a76a5d3079c974559984c6066aaa2c6c10335537e52d8b2314b1018e0318a5a817f046c1914063817e29640318b22a97f3d7c5274b239ebe297a084cb230356042262bc5e518ae056c31986350cf22b7c4b485830a9e152a439c8af10e6115c0b787aea92b17b485f545797d6302e71b8c0b118151463ed91b6a88b12042d9885506020bfc460542f85ee231a031c06314c54fee69e937ca7930abc1d8538f85ba1fc48e0532984a60eba97ac2e503a6558c97b956f16ce05cc139802ea09b1664aa7868f026a17bc0bb4f81807e05ac2fa4e41880e114a714ce4110a9301e004808a84e70e140df823880c702fc0318a5882130bcc0d18e29180e2152031ca5b0212551439180bf00c604247b9820526e621e41398a5c9ba7374c5034109ab4e042277dc0db188139461dc8367087138c650382f313a9324650582f313b130be34a839f826a00fa084c39f02121c0a5f3c10f05990c6e365827b10cd042605f8a59185e0c6c3b6839f00c61d845f38a5b0d3a5644aa08a6116f621fc7eb81092b6e281a084ca0b021227625f3cc2f073e21fc1ee831b00c638c4648944517ce515a718c3dd292a2f9ca5f4c9183a619a443f83dd10f61f0c2d8876d040a205c2fc869d16f656446488e3117ce39440848a069ca34fec4e64e319fae2dec43d887f054238c40848f6528a22802718ce31139932462e485d1010e34f4017907305c24f22617c39f0e463244545869d2b2230bc43f83dd19e6541a617c5211f0230ba648d04d25ea324418d839f017e018c3b0820510fe0f745538e512652296c43d887f054216c440b85f916f63f5c4ea8f651df54ca63b082e50b9217dc1c5844d018e174277dd3291df623941f78a1ca653514451052f58636018c3b080bf1ca25502826c39f2b49394602f8ef11f0234f2648c39f00c61d8451f8c911ca227445018a390eda2dec0844e518ec2280c51c8ecf16f621fc1ee93cd2ac628d478095b49923018c3b08a3f14720c6c1cf8817192227447288a351fae3d946988a3516f621ec3f18aa72b3139463b089d1147e28e434e81d31fae56447b2866913a228fc2d88205102e17e45bd887b10fe1f0c3f183dd0b9217ac4cc836d1ca2286417288b308a61a2c0b995ae9ca30f3c97a4c918ec2109c648879b03a6017caa04c91a466479c01783ad2af650bc02f4be786fe0b94a6f431b8eda0e7c05f80630ec2205c3918e511922413452c876d19224e3c3b6932916f61ca450289d302130bcc1e28fd717ce3b3c43f8ecd1bee247c08981090636068c2795329940628bc4e88fd71d9e442c9944c91947229f45258a8b13ba17747b2910b10f621fc150910917d626043f285570a9e3242884cc0d109e4422826ca590d3a1d8440b87232b4a175c89b8b7b234e413451755a583a656aaa28c3cf06ce4bd65ee83ef1d7a00dc08792f4a07722cc9c983af08a6164413091c49ca302fc0318761293a40ec1cf80bf00c6))))) (q (q (q (ReplayFast.packedGroup 6 0x18c08488a903963dccac88829236e3aee32d865d007e018c454841305ba3aec22784531b6a03142e851b7aaba1f0c8cfd5ad0945422e3078544907b14dc13d81151f8a3af42d995b89053072c52e429b84f63af2084c063105221c408481cb1ee61c8c14d8a5d14c2296432e865b0bf200fc20e8fca853720a443881cb14ba298408481cb1ee60a6c52c48298212072c03188a1114e46dc414883d1015413652e8a6114b23f2e432880d10ce30ac29b811504f60ebc5f5824512be1dcc7e58776907b018c442888d0cba196c418805f107a229c42c944308e600fcaa08545265241ca414c0631142229c0e587231052422c3b0919f14c24ce47fa904ca33f2a444ef8a2725ea2f72845d4c9211520a603191b7111a197432d88a1106220fc414883d0212072c39185f90b62467c264876114b229745308f732b2a27528cfcf7314ba2964391805f072e467c28185450c2e48c43b3948f007d46de08481cb1ee6297452c80631142298414dc723101a219429b886510ce1c8c615827b022a0e5caae86110a061ddc0c1829b236d4ce6615933928724ebe5f289d8a5eb4ee4548519f93aa4e945308f892b0620344338b09185614dc1eb87770fb6068c8db502790ba409a845c865293941368458a829f0728244e144a795fa21747c04109821221c42534f81807600f43fc8425113919dea9a8524894f04240318677094e194caa78613022e4132253ca6100c619dc329861300c6072c08486770ca6129c3918c3f233e21747c1889d10561fec3fc92e31f021a527c1c0db1ee648141ee813f276e495452c8f831855495665f89f9240f0be41d25205941a280c5f18a04a33f194c8e8889720521fecace44a780c619dc32981090c26428c3088ef10ba24edc09f8135094e227233bc6772bbd3b1e21088988cef29848cf876109923b1c31f81cb1ee6205c4328c3f292a275c62b87232b2219dc2e8850328cd467e0e58f73187e5504ac88c569d8f018c08481cb233e1d847b98c3f292a481453e89bf1446283453889a106e225c476389f507ba217481452058c261c8cac885d1276e04fca8e519f8c223bc4567d5411ce1042603188a1114e577c03188a114c2018c084863f039620c402f88a71ee6205c3918865187e55042e88acf09921d842e794670a0619dc62bca2321f2283233bd19f18ae20346158867161243e43bb853704f60f245128a21132e09243ec867698af2a1c5138a751386315c4d2519f941e280450589b1132a315e4b08c568213018c45088a72bbe0424031883100be229cabd8613027617442e480fb010a04fc2fb90290ec22174aee410980c62284418805f114e072c7b987231ce2467c5418a2b142a278c53c8a9114a228242ec8c010212271c3b08a3ea33f2194a2494c29ce330fc631ca2b142a278c41ac3b906ce08de1798ede8397018c3f68237039620c441a8d3d1ce2318a8acc6531ddf05cc34a4e7180c656b4738865b007e104c44c885d089e114cab28117044a185c3c182b89d7741e42e885cd09de17dc3b3816f07161152738d5ad113a104c9014c6380c6072c6318d3d01e23fbc576956c9c3f107401f4c9f883a4952631c1cb0f3208dc6624b4d807e074e42e919e8397072c70f80630fda072c45495ad03a6017c75d8acb0946194c5a6803f248213d42e44b4d80c622a43f687671ce20b9442444a38946184a0e5cc9f00c608dc0e98b4d1dde1974329865b1d761fb402f92070ec200fc9be81cb192a003c63191592409318e3f68c6328022262903c7670b36212486ec2db007d3bbe0318b4d1d761fb4aec4b4d83a6017c03187ed107a3bbc3b38b4d0cb61974446937d192a43d401f800f21ba00bc03e85d0a1bb20fc86e825529f92d3664f883d03a6017c03187ed21e2184c87a8b4c9ddf018c11b88a703a6017c3b08eef0cb619749be81cb192a00fc819800f21ba00bc8acc0ef00fa172c08e85ed02f9437612a929c9ddf074c8198c9f00be018c3f690f10c262d368a284a3a76e17420e9c0630fda128c3b08c9f03a622a417288491d762d34738ce710cb6166a75dc02b005a4812738c7ed112e227442b9207206e3aea5a6c7ed1152194c5a691cd1139074e0318c1d193e577c03187ed1ce2194c0e995d8992b1afc2908c949ce3018c64f88a11ce1327e03187ed193e3bbc44c889d10ae196c32e954a9ddf107420f92f510ae552264fcc9f075e09845768cf326fe541a64fc41f110e22349be937f001e216407c8c9f21b9128e11b80630ece128c70f8bd30fda22a4ad691592bae22a43f695ad26fa215c3c7920104ca2274920863f0ca615c454f8a61299219cc77751598fda22a4ad68f2f0b1e579442b93ae9c3f578403144a380c6307411b84a300c61fb470f915923a2225c44c865d0ca600fc21094a6a2b3018c2518e71914e577a70fcdd510ba3dea251c2370946018c3f695db01e2456470f865b1ce2018c70f865d0cb622341db8261007d456642b90371f52568a738d3a11131387e03190292742147c30c44a380c61fb473881cb0946318c8e8889711321974a704c638fda00b442b8c63206e1e3c9fb8521279e52bc01f44a380c61fb473881cb005a4a7412a84a315da4ecc81444a38fda215c442903721e2184c8a2803e8627215c2519028846f018c11b83131a7a021cabd8e1f0b9a3bc43b386110ca6) (q (ReplayFast.packedGroup 6 0x55cc01f92af1dea1bac0e2943489d7018c02c8225021213ac3b48d67130644448ec885d21ea36a43d087a311561be28ecc897113e47644558da8930755cc01c89830f463bd2888c06300b2089408484eb0ed2359c87a86df1f0e184c9db81172a9e0c9c4558c3ea1eb1acc3c685190a4241cea5686129deb47ec30844eb80b20894ab9911121e252dc30886130a3247ec01780ef0d6600fc00781b724fa524a02cc059021213ac9d294b929964bd45dbd0f50c2113ae275810900b22edc42084ea976f203c01c82252ae6128a02cca611dea08949f9875f09d6018c40288030d6655cc08493d110ba220c448803f255e1bac83e92b915b21e4c28c9073037a0714007802f01ea01ec02c8099176e3562839d073279d4f465c68224a0e7530c75793d09deb018c11295730d6613ac401880527e600fc95786eb20fa1e4c28c8ef5038a41ca77aceb91dea184a9e7d3cf289d4fce11284eb2ae6018c401880502121da426289890d6600fc95786eb036e003c9cdc0f50c254abe7c391958ef603ac30a51118382399287ac5031b3113ae2758a60a15b44445078a130f8a2842275c4eb1015260e3598982931746dc44e44eb844a0424ab9898b094655cc27586110a063f0e52d8a5f1c3f29746ccc6a51b3113ae75c861309ea139c275498b844a55ccaa0943489d703ac7c3898b21ea4512113c85d255e227a112ca6100c604243b184eb044a1d9470f88410f86089c1028fc3215a201401f816d2a9d42b67b9955514b93f0e33485f9215a4fca70fc06302121d8c2758225044e19a43b28205113a387c8ca8fc327e546562fc90ad1f8756b48ca4e1f80c613ac44b885d113a04243b18225007600f42128acb14ba3dccaa786130c22110c9db850306461dc4a1d8d18844f184ca2d954f026a387a112ca61044e0424a6794e11f86018c084939b10ae533ca708805007e2244275876529fa43c4309861101ea03ac09a85190f12003c01782df290a089422a54fd8f8604243b2872318ae43c4309861101ea03ac28c8789001e00bca4281cf22524fcaa70c06309d622748f09370a99f00ec9b8539b80c613ac44d8897056e4e6c420c5670c2113ae5308063108222ac27593f2a88b28341df8a22a15b42b462b44eb80c6210445584eb02121d941029444a96b04e40a180d6a88b19a4a228c56a3b34bfc8ec54458bf242b634e8865215a297c38f922921f23abc29b9445143542b64328a01158a1a74509871f10ce20f4914484194c2089c275c1090ec613ac3db805f2b2e21027e1c80f00724dc2420c109117a13ac3db805f0ec61d940319371082a184c2e885c9026a17b42bc8385089a08b419044eb82121d8c42085e90c264dc409a869109d6565a420c06302121d9442088bd215a3f0a9b1c2df08993f0ea5a8805007e43c43098fc301ea03ac28c877b0f12003c01781b326c552d644f885726e243c43098061026a03d40758519001e00bc12c948505be08942265371a6e2128a856d1cd117921065308109108242b403188ab1ee61844281934527e7219c51283bf141d4d164338cbf0ee21f1498dca1321f228a2856c80b021221043db805f0076128a70fc6130bd24edc2e548419596018a411d31b15150c4e3fd84131139042608480631082208c32d865d0626387c85693450f7203c401f937f883a0ec2189c313007d47462e485d1010617da856c06310ae558270fc06310622234aad9344904704244208063215a474470f937f268a208c9d0889ca6ff387c03188570d6a1adc65a94b49c3f018c41893450d6a1adcaad90371c3d47460318109108242b49bf91d110ae4d143dc80f10c254dfe41893450d6a1adc9f950ad8d661fb43cb90ad26fe1e3c4768263296b00fc81bc41f2a0d23b63599036908304240318c6d00c6210432981090eb655cca5a880b14c2194c32e865b11da46542e885c90bee032c0638450a96b018c420865311522984aef810900c655cc3ad8841115223b63299541187d2106084806318da04243ae80630e46210481488ed113a1fb4a8d4c2f985e184a9e7c03f08a652d422748ed80c6229c45495df0212018c4209029115221743ae8da900c62174084875d2ae61d6c453885710621bacaa08dcf195e067445488ed0ba2016c18c89cd13960f7c4e748ed80c62174084957310ae20c4375819d11521d746578dcf0c26174406d805b240e0c6447689cd299e26b2420c06302124f3c1ee875d10825272903ca25141e27dc1df92069083217442054af8a2200baa53ca052a022d744f6549da10e523e4dc945986be27baa21c7ed0f2e407236bc6d728e2184a9e7c063114e4f3c45495dea7a3274c31789d8a79f0424ab991b78c26174409f93b6a03b1acc9cb89838f1e20ae83e86ea86270c4c69e80f11fdd0c4e13087fb083a3ea418987909053147c4c141cb8f323072084ca5900c604240e5901d0ca620a420591b714b920a60318109203a20a40e58a5d105616643b088a90ca646dc1ee865317621a3c2f793399b76421a415c6531152358c41585970b2256b444e8611082619da8dbc8a9267140760848bd3101620a64148a589d77217480e48299052018c08488a91d76194c30990a30c223bc48db93b3881603dc918d283113946de03188a9236d3aee08492311052072c7b9959100c6102c4548ebb267355743e1889ca463) (ReplayFast.packedGroup 6 0x5896579920eac470bf44635621a8662202a5fd4bf14952c0658087c0ac3f1eac5be561d805600a43de561b8052071458c5619805e03c4a97561786420c8c0e28081005d401e3979006ac2b0f9c160843cac2715fc82b881eac23233c5f58017034a0852b07c41f11355836318815782ae19d2b05c2c11035582601f9037883e40dab03d3a1206e581601f8c9f993e03e47f7503781ee53bc01c865d206e548e2909522993f20141308c9f0d7e14843ca560390fe0f7467954bfa97e294ab00cd3d27255156a2a8a22abff090c11f82a70405439e35f90e7232d2a761a48a9d1b0e547271dc6b31c7557f60ad815900dd4cde87c933710c91fc645982dd0f2e1fc44224f1b94463c6c4d055fb909632f665e8844a337104c8cd55f98f8a29329cbc6b30f2e4e5aafbcae52b9957d62a0859eabe70b7c0e091909ab717bc2cc8d5aa03b1e5c45387ed113a210c3c6901d0b324fb2ae4c3e318814606036918091b71f7c46d52b18bc6307a057c5e7015d32163a58c849d37205c9584c2590be30921b2c3651d35394676c8e50a7634ec42e44cf18d6633c2ac8c3872b21488642e9220aa631c94ae45269880e49a2a3ec03928f930f661e85c8a9a71af48af51c18e8a304a343c68723814e3e393913681cb0c1407241db8d52076a921c687271d129e45084a68e571cac9215309801a4c2298fc6a5263d456645591588df3196437c427385be09ca958c6ef2a6147f642f94d295d7051c5754ffd90b63ff2612c6bd184947d642e92b0a3d31ac48f44ed390b647d26d6c36b1da5367e3608dac8a5f0e5c6cf431391520c4a232c52f08c92ac642f8ab0a13700f48fe4fc98a5e3f22840c85b21353cee3588f3a88d711ac840519187164642af8cbed033a0d9c73782f30e5a0ee418b806d00ca57acaf78a591d2a29746f48c6115ba169c2da901b1186256455c84630aee19caaf7c72d2b993a563cf8e94abdb054c33a41db8fa2076c37b55eb8fa2406437b55e98f9e2ae2af3c7db03be2d2a476c79711d957967b98854abc721d4af0c53d0f75576e4268d5f0b3557662438a02abaf575c39b872f1389575e51e87311369574e8bc81c3048608fc16c8202ab7346341204c8b8d2a322c30a4b17837a2c5aad7d46520fa1e4aad2d255113d418e08e813902f90da61b49062ab4729c453995a514f552fea5f8a48ab2b015408c808aab230c8c06393b7027e1142ab6caf70645559639b89bea8a7514c509556194b227544dc8fbf14b9556e4ed89ad19ae273aaaac2890641554e76a89ccaa9f0acc101554b952a1f3454c554995021f3454253fd80764ff276dcedb150954c6a1987c51525547e2ad85390b3954768d18322aa37121c5205155833a4552a83c18f001d287e1ae8a1ea897512c50254fdaa62298aa67d33d1509525e52687d714a54de62888610981343d4ad642ef80da574a112c1c50dd5016602c93790c26533c084822505de43d403186110ace463402c937910e2220c44594970f8644f43918c092a2539461648e50a92f018c02c8109044a43949bc82ef0f861c8c3af9496a3b3159c29242ef80b2018c084822526f24764a7e82eea99f21d45a186df299d532eabd9264a8a72a2451489fb12e22712177c6110c2621c489e94cb10ae221c932802b005203ac07782ef10ea1b7ca298525007a2b241349330a8a70034a299534a9fb0164031937910ba532ea658858a9c300ac29254cb8da621d28ecc06300b2184c06d9379227a55cc8ec951f0386532c44f88570dd62d0ca67c119064d532e031913d01b6547c0e191ef28e1516e53a815b1349476606d913d10ba476444f93b707ba516ca58c1c32819516e50389d518822872a27c52528931ad442c53f394be44e452c53d3945244e45115379821208949bc8610a7a3289c1ad89f8a79f1dc49c5ca5b0f8a297a9bcc50326e32974752ca5f14b23a9452d52ff885221d292ac03b27a5481e42e8421113d476642e91958846227a752c7c516113946728843d1d4a2762112c059021208942308764844b0164230806300b208944018805007e21d48ca8acc92471dec43a428f887210ec14781211245089602c8063227a089280ac5370d91260e4ed869d13b90896031805913060164112872323b2281ca58861301b621d4566810113aa31045118a25202a286a8ecc06310ba227c56591daa15b28741b389d49307184c8788acb0c2221d4566877f0f0603ac077800f007e1b5e0f3938a89d706fc94b42258c264dc4878861101d61464566914480b30424031872300b213ac4c18225152a2a2c4e38a9126f21f1484e8c351455089603181091306476402c822509d642b492a86d6a2230df405046d7a222481c87a86d6a15b476402c8109130613ac0318723215a512492ac7230f864274a894c0990b21ad435b8c08a3b3018c084805913061da4a1a91d911562274ad686132a9e4edc2218322a3b3018c084805909d6260c88891d910ba481e52f86110a06533487c8d9914494766031810900b213ac4c19111113e0f748ec86110c26140c06d920724aa4abe3529344a3b3018c1128059286a4bfc36bc6d72305444639190ada15a283c50989b1142242743e28c35140143d601d8039101d42764558bb0930729841128a07281e070c190838520fd1be6455909c89d7298403184eb100a016411286b31ace))) (q (q (ReplayFast.packedGroup 6 0xb4b5c85249da33b449b245cb90b6323c2e5569d81d64992b2ac611007a00e465584a2a763216c4048ed3112e104c45e52e18f86446e88d8867197e2c2462b511b95222c2454150d790b61c2e8db889e8dfb496c3b8869f150228dc60a8a708b9712943088ef11eae216c8db889f0dfa2162252d2e1094a1d3cb4e44a5a5c2197432d87f30e1600fc84a86532ab6216c6d78f570b96130438d82a72d761294842853f108d172e010800b0d765a4c6be871928ce185c23481f90b9603ec9569541071a17dc08b80cea12b22a4b4c470b8cb6197401f870b212a421402f509590b6196c32e8daf0e16003c3298f5721ae4ec2385d2e124a219747ab800b0e1620fe02f93131f0a03ea385c65325c21aec00587570fe6216c32d865d1b5e3d5caa0870b2d32446c44c8d7f05661c8423794670c2e172c07d85f7022e52ca385c6bb0eae49443f9865d10b622a441f888d1baa1c2c6908721195e073c61f90948e17002c237870b0c2e0ae407d802904d54b86970969d2ca9556e42d880903de1c64aad871aad3b216c32d865d1b5e1ac4b6084992d5d59563298f57187a17dc32d96550d76216c32e8daf001e01e49b385d0acab4b8432e865b1eae216cb5796552d2611a4ae85441a882282aa85c6b122bd4b8642d865b0cba36bc3298f5722be1aec358969d2762003c86bd0d70ba14a768148ac51d5e2802814ca15188228aa7abcf570d721ff464f8aed10524e7c67b4f5790b6542c7ab87f32d965a1c8148897083e4a7255fc6bb157e00fa94ec6110c262bcc07883ad2a6a00fc00785630a224b84017950725395b2e42d865d0cb636bcb65803f001e4f2e07c93c89eaf216c64793cb289a3d5a7efd53510b6003c6d781eb100e3f7a7abd6cd27962bcc7ab915ead9b4f2cb4386bb157e51ee01f8c27883e309a9e5c85b191e4f2aa04cb0307654f2e32d950b0ed650249e5969d28f62bb2a04c85b0cba196c6d786532d96003c07c940921ae1722b65c85b2d715afe5148a2118262862a85c85b2d7e323ca2696bf10b6196c32e8e4f2a164efcb2a86bb27695b263088af32d8f216cb6356bfad7e5a1c42d86130c222bcc07b803f2d8f594c35e8ac8ad8b309c01f4c8d82d23232b5dc5d10b9217dc03c96baad871cfc3a089b4ad83194c32e865b10b61ac4b1e86e92caa55040e38aed162607bc07056bf8b92194c2fb885b0cb61974a8585d100f2216cb5dc00f2d731aec42c463da6ca18f45118a2713663efc4e7463d92e65aec34f863d2d715aee53a8a3b1bfe270a4b9ca3714e237fc4df463d8b625aecb5f89af138626b4a8a8edf17fa0f3429b863d12e60f2c46556bf8592304c7cf89d0ad735af4b5f869f2d7226e40d39138ad7f29d462f8a3aad7b28dc62f8a70ad735ae4b5dc9d91f3e26f2b5cc9b90ce619d466b854f2d6f15f45fc56b5941226e2b59c4bb09ed5ac630885250c2600ac8d656af8cb61974b4a56ad83de1c6ab55c32705020ed2ad2c8072b49556e35d84c0a3532a548d48a28a237108488d4ed19776496c40c881b2ab649347df8ed113795aa6811834cad4f2a248d08ca513815a9632d88030a3e20a430c86bf27395a8e12a82d3057146a64d389fb14ee46a450954e19de253843c856a193125a7e09d800ea9c33bc4865879481131744a33808908e65382b4ed0cb00bd5026a0485d0ad37196c5b556998826446ab4bd0790111428640090a0ad2b1304b2a56919406284c506873b2d215a4eb29846f2ca94af695e8322ad2328145018a0d1422121c6c7568f90021e52b46ca1316ba27ea6d7c00d007e13044048daead1726d40d489d0aa171af401f93a11012542ab44c809001e12ec6be5687883a3b4ab42c0f11a0a05ec068568394560fac4fe56818ad215b438b567f85560a9c38c567d94a62a4c5428c37148159ee15682b10e3159deb3b89e0acf3558452f5677949e2a044d389c506d228f2b2cd659149d59d62438a30ace7121cb38c1a9136937165118dc5239159be12d879d0f1d597e615965eacdb28f43e38a3aacd739dc54247138e26211a612c5670ac63092b34c2570769599e25f8474accb59545b38b150e31598e15b8810acc31f1c5844abf897e2afab2fce7d1475597601e803b2a6a1842b2dc9db05e227d2b2cc7c714993a7674e8a7aaa171c640fa81952a150d5e513835724cd595e3d38874acab1c748c68716aca7159c2b18716aca31c642b5871cac9f1a943b9564d8e6230d2b25d1730dd159262c8865110965596223869497732ee4ab28a36ac8f091415c5267a4ce29fa688cd110f715596ab28a7cac8b0b9cb21c27f075d590614481cca41f2bcc12e8253241d2b8eb1e8ae30dc958fe4d189a71ebe2682a2ad455144958f637482890dc9548ea9180f72a6653bc0075523807200eca915627ac4e2a02b1dd595064d58e616e840d089d58de01580290f81525ea4b8a4a86a70d4c625563585b658ce0f68240a7934f241da5631909a210c15582e6ac5f29444d489e31506271c1b48a3eac5b0b6c1205621839a57faaebc06b016553e627f84fd0a7e167aa2dc90d035d4686aeb8a8913821d2451c519794ea516c705867886cb176c1b2446d89fa11b48cb4bf7882e46821a8c35117ed4e8eb1094f92c4231ac9d1562b8a8612aab14cd7121f543be513945b21dd589e53e8a23137e29fc9c0c7312701) (ReplayFast.packedGroup 6 0xec2ad85cd0bee14ec68c947924aa460c36d93fe9a33215cb0d82d505ce211c68ac6e328e114ee064870b00ae18447788cab0ab614ec9b6826924a21294084861301b63454a3c83dd24aa35dc42c8ac9219603bc423802f05760b846ea8d19253a27344e793e70871346681489e29a2b217461f8bb9945627f44f18a1507be40a2575c3dd253a2752385c26924a2550473880c9894a09a408480570c26184407880f70e160324454840b24611c2e77891b52a1a1ee437ec6b703761b9a064c0570c22184c0788af3094a09a408490dd04d24944aa080570c22485430980f701e22bcc1cb84a50212140c94190270dfa0f7401f85110ab62b24017817f04de1c2c17081b31096221c0644acf8e4e1ccc51b40c98ba2172442c8579032e032411e470b95463dcc5dc8a5922ee4e9480a95832062219c5848777022a514237ec0570c22184c07b80f115e600fc28894eb159109a690a80570c261844134913d159e1bf4a6885cd0bee30c486b46fd894a015c3088613242a09a489e8acf00b2140caa086fd094643d40758ae310ae1c2a37eca0715421bf4abe8d18959f102c57980f101ee54d4007803f0a2253aa134d21500ae184413488bd15d62b3c9b6942d27b2089c2124acf95d609a45674aeb894a09a445e921500ae1844281861315e603c407b9535001e00fc2b385111952089c44e802f10ae0f741d68aeb1de206ec552819b039e27bc1988a5d10a24f3a575d54124c109a690a80570c2618442528d1500b22bac88394d10b9a09a442c90cb10e93b4639696ae84d317dc42b885d255a499401480ef022e09a48f28a1d1da206f4a744ed1954632bca5981b70336073c4f78cb9140d2bae7788aea9a2b015c43892150c26184425280f101ee54d497783af110e216443a90cb168655042e885c9143a1d8c3618579032e032c06492c51da24d9452e87c51a294bbe5818874a41f483c1d75261a76a27ba90ac03d00ae184465580390946401690790049a2b28e45438a73151229f489c857f23825a9c0ce8d14a19b054c82b4f57810a0ca26bbc85d15fd015e02b84a50212194c32e865b1aee38467ab803e9aef015c25281091c22494432990cd220e534498984a10cba196c01f86530cb6166c90a86e31aed48563fd8843108e221416b802f01de54a2883c5d10b92519c2fb808300f2437684c8ae2a19b384402b92510ca61294567847714b22974914921514713d5e3fd88a905ba57ea708c057094a04247ab90cd111e221442b80570ca6196c7088843220e1ee2866c0570cb6194c25281091eae221444795fb1126494432e85f921ba49827abcf571c9e434486684992d95433602b84a5021249442fc885915da433486587fb083a14fc42382db24c32ee4826cf732099485639f880c9eaf015c25281090ca63d5c57f85d10b9217dc04180790f724854372510781e24f245764f578ca6550402b84a50212494432e865b0bf217442e485f725de020c06580c914c2441c930859b005e3d5c91c82e12b7251227abcf7327423d5aa24c2e104860a2442352619ee600b4970962127422ee47abca591f96297202bc6531eae4984a2494d1262617342fb8057110a1b64ac890d6a47f1f1452e46d994c2168650e83a9a1f2281a16ac38919d5015e2d08f572892534498980db09421264930865d0cb65b2c0778057007e216401786db0db248fc209832705aa0a2c5038245055a0d3465783a929522982abfc9dd078a2a2a91fc6530b424984a24849926265b2c250865d0cb622f4077803f10b200bc36d86d9280200fc44c923f05560a2aa24c65324c255042e885c90bee031c0659449110a2174449957f13dd51262d08aff0b42174432985c90bee01e4a24800ea4c3194c2d08f57187a17dc930849910e22214b6096cb95fe003ab60c6530b423d5c61e85f724c24c4c0779264ad5f1d1451c5261a4c217427abc5a10cba196c7ab8e4f093254de868800f25c300fc12e95369eaf4b8432995411eae21744f78893110a17442e485f70196031cabfc451276b2a8c53089d5143a0bc41e78ede9eaf16845768aff0ca6129432d84c5083a17442e485f700f2003c84c8f56a5c316843298871110a2bfc9708e4f09324ed2970c5d10b9217dc930c08324c916869b385a0a117314c97f8d968b43168432995412116435eabf8a06a1171684329913d15d7550431eca0713aa20d450e45a195d6194c2d0888510ba4d9caa085d10b92016c2fb80c7019621c44f78a6113aa0bc41aa90c708a228722d0d367094a2164576828d15d6194c2d0863f0bf255042e885c900b617dc97780cb010603241a4863d0f6e27bc53089d505e20d5418c90c7033a2874930908b076118f62e485f725de0d2443888a510c655045508763154e27bc55189d505e20c640ce83af033257fc31e4f5788ea183c28a83b304a6474401744a595d2216c64784a48b971ac4b298cab0dca587457144a5894a3d5c42d85cb21ca18442818ef1236e226c44f88ab25c12eee1c2844c95671d1451b45cb894a3d5c42d86110a063bc48db889f0f861fcc37e8bbb1eae12942e586111de25abc9d887b70c26216c86b8807073e46dc44d88bd007e03ac07a8f592d823d64559800ead830034237851504da1c74b5c802ead772a5439c8a82ad730b7c226821905155abe3088ef110b631bc25195e30076)) (q (ReplayFast.packedGroup 6 0x167407a92e1075e094cb0c40f580ae03d420e85f9093604ec5c48c2f954241325c4cf5922bd245676f831904f6342a46bc86713c51c2e1228dc08b3b107402b859d076203c4994802e8b3b00ac24d83b101f2420a07ac0f510e9155e3ac823a81eb107402b84c90b621edc21480f5060a525489e83af076221c44eb902304a6097415680f9110a00bc1a6800f10b214ac22c869b0d76487c550805b14ba29643658557033a0814927455794b64a546c786cb0916255446b8915003212940908a5e894b27cc4c98b8913d104863e28add103609dc8eb40f58cba196c02b80f502421494a9b4121893614f4794861681eb002c24890828197104c402889c80f33e1c9fb405780f2015c0908613159643c4308851901961fb44538e65112e215c07a8e330f2e52b207ad66f2535032e02b8079024243c430984a50aae03d42ce80590196167402b80790c2214648788acb0c26128c61788050e1530be90180568e171acc68a94ac8b3b015c03c86110a324a6c91987a319e103d62ab805700f204848788613094a1c2c02c859d01973bd407a87a30195167602b8acb291a048403c86110e16184c2ab90e500ae2b2c28c90f114c21acc2ce94ad1f0e456461f455780ae048456580790c2214642ce90f121ca184c2528aa11c2a00e408f90371dea03d409a8c2f04de003c34888ab02fe096436085eb198a0c1433181b910ba066c9989333252a073c1028a6118ae1a74365912916e606b42ab890d11ca1f44150968c998b01e409080571596184428c859d1c2a439481b8039185e22ac6624e1580f21c2c71948ed987e5622090c07900ae129409087ed0212399470a86b30f2e23b471d8d4529da41ca732d0f10c22184c28c80eb1a7a451270ac1211c2a01e4719d44d0945385602b80790fda4a6c847966f10ae4e8444f4829838a3992385c0570753327c84796088243129403c88290242015c86b83a923422a845da8ceb070a4cca1d4c12110521c2c7198e15007e047c1d48a31154e2d3452f8a0714ae15fc78284d3096223943e88818a20f24448eb50d788c25134aa0508f9006147c58896a4a0631d1460a41219052048486b4e339596015a70ac829024229825bad1e10849048603c80570c26048407588f290531c2c03c80571052102ca918cf32d4a00fa414c05700f24a6cb2b870b117a015c41488032c1120a602b80792536595c654889d10ae107c414803e8e172dd470a807900ae2014209889f10ae327c01c803d21e2184430984a30a321c2ca564e1580ae327c2d08057007201e464f812114c138464728f0496eb2dd489e8a6100ae327ca1a4b7580f2015c64f8039198a04862518461289901e603c8653094a197432d812102123842090c65d0cb600fc0908a308e1742147c386e324b1048631f8653154e01e41d4828d00ae327c89e88050e1612945039541176a29843b684771ade295c52f8e151dfe15fc7678f050cf2134c26c8adf123a052c25784b10022234455c8e33024a04844ce8015252202141c38205049e033ca4e817f1cf12d3623b9540931727447578a028e17015c03c839f227a435a1d4c4a514b501e650e805700f24944530839f0751110e999922926d501e632984432a82129402b80790e16262c42b885d13de2d3481485f7293217345ba80872ae63e1c7bb5029810a4f0a5a6d5151ef5262e32d865d0ca622f401f8057100a35bc44c8b8d055e3bc484287908e17197432d960500ad110e38580790ca62a9c25280570cb6197445e839f2666262c23b8b4d08853ba62fb85c8931728fc50c90f914051c2e02b8079073e39c203cc8710ca6129402b80792a8211dc2308a5b14be328c52c453b86fa0d2203cc057073e194c32e865b094a14ec03c85f708c22dd203cc057094a196c32e865311120e7c29d85190a4201e42308ef080f3174403c8083159a4eea29dcaa7293217dc51894670ba211dc0548a5b0e66295c50e803f14be281c4ea828d0afe0d9c26984d91cde12c447488d31bfe0052221c733154632bc4f78a57143a297c50389d51ff615fc73783df0772134c8479395062d0e7e64f8aec819306fc11e4057819214ec45580570c261294221810906261c2c4c587f9073e30bc01f882f1a331054229498b915618444c5889d2c9232aa385c8ab2765110e06480570a7622ac30890e50c261294604870b276e435c251942d1956156c19184430d292ed6396873314791c2e4558611081622742b3920f101d14ee02b80c90c22140c87284a50e1601645da8d19114e14ec2cb859119561494abd898b08e600bc3e1961b1aef29645848a5c9a3329745308a07255e43e45124bb58e16015c06486110c262ed4453853b0b2232ac4c587fb073e1a4c2f58ee8976b015c06490e50e16184428184a5176a281c5308eaf13bd2ed653092af2b051c2e52e84a500ae032438586110a06296c6cc8a5e8e17184c07b8611114e14ec2cb85910a4a54d420e95208a77229c30992e30d2a17acac244418c22184c07892ef1ed109a617081bf0485032e37e800e819312941348109242a015c3098611019214ec4548bb1255a032ca688cab285a2ed42e6844105ca111c2fb8021019d032e02b86132a82032c09f84a2819722a4309889d0ff20e7c2e885c90af2032c228453b819212941348109242a015c30986110e165344778936d1956) (ReplayFast.packedGroup 6 0x3104449888500be201411380f50ba2519c73891a50a42015c2e485ed0112197432d8cc5073e18f403e82d91b6a114a620c05f171a017c402822701ea1744a338e71234a146429080570b9217b4044865d0cb633141cf807d1b6a00bc42c82550efe0b4c31e84132d720ae2580d05f23c626421cfc5c90bda17442bc839f21051c166578aa313aa281c7ae8a60873f003c0148b012601089e574805e81eb197432d960500bd022602f839f011255ec4794089a27a18f202fc0570112194c2f486131e16439430887b701ea32ac02f803b0b1a158c347869109fe22ac08b81770186173207ac0892b2e015a044c0571882127c04480f50e0a089c23b8aa11ee6184428186c914fe2a046cc8a7c844f015c24f849b1a16216c6e0822710b1370602b849f0936342c9d894d11aef216c308947926da4f642128897088a0c8a685d4d10d85310638280f50112342c6204227844e21749d888070d761c3c30996b12b3a0d32685d57b2a160164685885715c61842685c6130882128a620cd0b188203d402b87050b9e022430886130276128c8db85d1234a00ec87a889d117a35dc8d78cc49aef0e146bb8321036a549a6bbd43d153535ae64c800e9a17216c382813b1c65310638280f5011218442818c4129964dc2620c6110a0646dc42d889f29961f0c6bb470581ea310402b8d6b093e11dc68580890c2235ac655856300ae31049b6849f0f6e017c23b80f510b61c5c34d87049883015c6b5849f01ea534423b80890c2644f42e686112caa455c27884ef1956578c01d802901f600246208c5310ba0e3c10193c514b24b14a298bfd299931066b580890c2232ac9b6805701ea53442e684ef09ba184c06d9157227a127c23b885b0e3651e4ad283dd03e24f146e29365188239444d64d6b811232a611b8056987b070411d46778ea21ac4b1e4441a1ea04fc44f4253871635aa11bd5c51dd503d6044823701ea015c24f950b2a7e184430985d101ee30f4016844104a619da61eca9b0a7a5894548c1bd215108de11b8477011246d4a6988d794b620d69148a5888831074994423788821edc04480f5046e015c2e786110c2604ec8d280f7106a00b48029535001e47642928257037232a42b183210516215c662821f290920d630980f70c22174454d851125c25892220c08901ea08dc550886d060a0e5c309913d10ea110430880f72bc20a0c144850304de0ebc927841d040a54d452d8a5914ba5a7c365817f035a243448e8a5f0f8a54c41268774846f457c35e86bb2d3d03d604480f500ae127c11b4253807a015c24f9099158258f40dd82570ebe4cc211bc61315e603c484140f58112015c579861301e24d9c841408980ae03d424f85d1011208dc12994670a063ca47e1425381ea0224a858057093e04ec32e865b007e1074a828a5d14be4b840078dfd095a4c8452d423780ae127ca65408981ea015c24f85d100b63ae42f6865b0af2185c28191a51c3e3ca47388aed209a20d40448053046e277c5488a11134a0bcc1e2836d1dbd08de209825310ba3d9c1a68dc1003a073c27d872311ae27845098c3d046d235e56e882284a7235c1298d99187b2a544f083c51425094eabf8a0e8113127c2e88eb90bda15e430b908304a60224014961d0a4a2de4375800d0ebe071a41acc63187a4abc41a504d81ea413457648d791ae219c82f911313f9413602b849f0ba23ae42f6857926fd3ca642d87510b95387e07a8057093e174475c85ed0af2185c32d8871110a30bca27483593be284441a8a26987b27745128835141d30be3d9887496374e2c3bc4895a7161dd2361c87517921eea0a8c1511b8503d632e865b01ea00fa155ce9716363f2207ac05701ea223c32e865b10121b0c15584911c9e185c629800f10b2064c970947085571b0c02b80f5111221c4404865d2af6173c0bc82ab112a1f0c2fc85d1185e519c28191a51ce2446c662838508a92f1e42d8f59178d03d632e865b007e1b0c07a936702752f26911887481eb015c36194950cba196c6c28bc901ea10845bb88bd244103d607a80570d8630f424894d1001e0c9c43694d3033a2a849a94c3d9792015c361949501ea19742e8957b28ce05e428191a51712387c2098e71198a0e1416c8c3d110a115261ec413187a0b6400794610333066442c4e1fa352387c9994c3d88e621625e4c0f500ae21c461e88851e52124498984ef09ba003c5e4908a9e5321c444280f50ba2519c2818a5d1c663a92738c46f1b2138ce7ac88589c2b14dc29986729b830d3c6ea8dcf08260d2268acf9f137133c625d8474922b1ddc52e46c381ea33c49b386c28e0b4ea4b5d8dc11d5e4f12361c0572476010400580090cb613242e8805b28ce014c292852b0a7a21d43828f730d86460c48a47058992216c42c869b1ce2104c38289158b6232bc68a96bb1b8232bc48a94409b83278439c89da922b219c1e2905f122a4f1268ad3a910aa117c245894d12a234544328867288218d446e83c707aa273268ad35b15064bcc4f14cf181ea015c678847709224c4c0078d970852534c43a8d0b9ee62a849d44cf18cb6015c129859f01ea17242e890830bda519c21480890a061494237887522be3dcc6628859110a224c67882d92d2d33c6999934518c533163b2859d803a13ea129c02b0936420a07ac65d0cb600fc32e865b083a)))) (q (q (q (ReplayFast.packedGroup 6 0x140c2378245055a1c8444a8a5c80bf2d0c5c4876280af015c02f80890ca6229c851408981122b2c0f3817d00be1fb4732803e83cf015c0f3805f24a205f40448d97044e0c4c64f849f08ee110a113c039007a216c67b86b92cc9079e0448c9f0072128c0bec05700be365c044865b0cba05f40f3803e84470b8c42241e780be22a402b90330fda0b742098227109641e42e884e90b9905f632e865b007e02240f3805700be365c81987ed292a05f40e98227010e55ec2e684e9196635620bec65d03ce015ca4a817d0112017c6cb90330fda221433182230922003c03f85cd106a34f401782d71b7d088e3318c9f00ae174409d96a128ce5a2473841e795da017c02b8d97011240cc3f68223044e575402f80890fda015c8198d970446089c0e992510fb618f4248849f0cba05f41c7883509be003c52c8a5b0d3a23b465982db03ce13b412042279a7a00bc16b88448447197402b805f011218f4248884d02fa49443ed8705111a127c6cb87ed04aa20d426f800f0d82088c113425580ae017c044863d093e11dc8198d3d005e09549fb828b0d361ae40ce8a5914b61c9c366484da47657549fd800e8e0b40cc41c82d726fa00bc00795d502fa20d2113c38f0e0a016c08e860f0f2a0ab41138c3f1b5120d60778eca8c7b18f43edc65d0cb6581404445cf8e4e2fbc11e40fb88a60314227408980be494402b8d97011203ec2e7849f09362baa2e7c08900be03ec4548057106a173cabd8d970c22184c67487db1c6646dc3f98f350b2a14f4adf884d09f60b9400e47db80ae173c02f88a90626102c07b88ef25a222742299535003a1fe441790e089e3163c01f40fb906a022402b805f1b2e184430994951766127c655803b007a1f6ca6885cd09e22f1c07d947918a610948f2918303260c9a07dd4d100ae126c02f885d1ab232ac01e803b01f603bc8f281b528e103ee01780fb037e0b8400490ce978f534402b8611195600f442d8d77245651e419c83228fb720d402b80890c222ecc655805f093e4db428183051b2e0e5c8da950d204e5b24436817f037209bc3ed924e9767017c92886d9106a015cabd813b0112184402f8d9721ba022441a839700ae55ec09d94950c22140c182805f1b2e21b45d9858f2cba1444b648563001e13ec017817f003a09bc3edc20514ba296452d955d0eee1c9c3ed824d185656dc4904bb38c2603dc802803e906b022402b805f1b2e49445e3849f093620d4575c61111524db4655858f1766210c17187be906b2f1c6c9805f24a2022430980db106a21745759478906b015c0448bc70c2232ac30980db1b26127c23b805f24a24954a3c885b1069364e0448057178e127c23b805f24a2365c3088af319565b1c52c8a612b061c9c6c94e3380be22a48cf4d7da73600fa68bc1f1245532a61338f6898b7216c6be4bc79952022602b805f0cb61974044803f0ff62f1c7278d1709364c4c868949901de00bc16b8c5b1b7d387e41f8a589bfb07bc6e2c01b0479345e5e38e4f00ae126c02f865b0cba022401f87fb1b2e4c4c5dc80ef005e0b5c68b88a9109613a4a4c4d978eaa042268bc05f0cb61974044803f00ae2f1c24d931301de00bc16b8bb924a2127c72787fb293221b427484ef1b7e212c141888d110a0ae462981ef11d92f1e02f865b0cba022401f87fb00162ee45e3909511520b740848d170a4a57425e3c65b0112197401f8bb900be494436c4bb981f24dfa044c65d0cb600fc5e380890cb6197402b8491001e4b84a688e4f093e017c9289313292a36145dc8d97293251c47c2832309d206d49208392978f197432d8bc7007d37063f987550e352f1e044957b00be015c5e390990f724c925e3c0892af6197402b85cf02f2017c5e388a905ba104c2294bc780be49442fc86d9083a21b45c48a5914ba29847e5883f8e4e296a044c65d0cb600fc02f87fb0112393c02b849b093e494441f909511520b7420981091096211427487bf2ace526241fc0892626036c02b8491001e017c3fd849f08ee494432e8dc51b0a370441f8bc7106a2ee642e8421283d20d65dc88352b05371604480570922003c72785ed2932370632e865b25c1022632e865b011200fa681c383003658d2113c23b1a060ae2044c05f00ae420c2e88119279218f445482dd082641e203cc2db2a2d017e03c865300ae184c2f4805f00aa173202fc05f00f2194c02b8f0b21ca184c8788acb0bd2565c23b8089206e47bc09a8cf70d2622ac2214089807e00e44028227001e1b040444cc5864e0c8c0da839298b70a2462d4c6380363dfa620c741138901e602f807900ae2ba423b849f11ad20a69148a5a89bf197432d885b0ffa46c4576800f09be2f1a1cfc69d14b1088e42e866281eb0e3c11d407980f2017c02b8acb21e218443098519234a03d4abd813b005e089c97c91b7001e33dc36081b904b201642639331033613ec1118320844f00e464f80fa81eb32a403cc0f500be015c1138079292a55ec09d85d128ce148428c91a51ce200bc414865d0cb6017c02b8cc5007e003c12a86c129050226015802917b21f04290948880f3197432d803f044e03d42e8946700be1464290808900ae310442b888510ba224c1cf8c6300fa01e40174c638ba2016c2e485ed2106003c08d8d0b072211446578dcf18c6422475790c71401342e3af928e873f) (ReplayFast.packedGroup 6 0x1bc44029207227a314c42d8ed30d72089c15982af21e21c8490981010e460a3401e8a5714be281c50e89ef09820d6c3ac89b9131a0b244768ca49567282c4f983df1441255e39c8ab28de3314c01c805f00ae2a7c5218a5714ba297c50386f100b2296c9c5872d15ba073c4ab885d0842319c50e8b1b1712275258dc72d18c21a94af882f306ce39bc73584b11635255e52d8a5d14be1cb402b8a4318c21a949c589ef05f233d411a88548de3281c52e8057148600f442d8ed3101242041ee8421056628744f7895706b60be43788e7314b21ce489c8bfd200212242408b5d0c26446406d8c0b074a0ef45f54c5380be401226fc72d0bb230dc40c95cd09be19ac5724c3fa76e184a5f7ccab15c52f76539872d14ed2f1e6a88b189773243c0d64bb3807200f440286b30f3e35149fb92cf20e52e265bf90e906992dfe1a3911106992c6e4bb961295db46949814a9da0ae2b7c1dd843892e70eec56f49578d76222439048bf8d7222566e59212911311bc30846f18d6249aa32dc2c92309017e32e865b007e017c02b888880bf015c378805f193e577a378c05f0396287402f8057153e225436986f10d361acc55086c10d7e003c45f84210c7e010442b865b14b6295c52f8a59211a57bc4ea92c3153a1d941be85f3133a007495890e7146122fe50e863f00be327c503895714b6295c52f89ef14b242341ad83df05f225c41998cb91ef6077437984a3117d255e31f805f193e281c52f89ef14b6295c52c835b07be0be44b88333197242346418f7b03ba22fe57589568de3017c44a86f108c22a82378c6d300ae225454f9183143a22fc52f863f00be327c5038a5b14ae27bc846835b07be0be44b88b5d06663dec0ee86f10de6128c4b98aeb94620be41ad83b9062e57c402195ef0ebe296245fc63f051a017c64f8a0714be27bc52d8a57143a0d6c1ef82f912e22d74199908d03ba22fc4b9c46114b2255e5908ca32002385496948bf85f20f7c1ad83b918ba0c5c737900300863a1445f87cf0de9225644a805f0396327c02b95de912b017c02b8c9f2bbe1b4c52f805f0d72216c44a87230e8e42844dc489580be1ae402b8a9f100a327c146863f14ae2874503908d112a460c4f748958d72216c32d835b07be2d740e78faf0e3222542568a59190628c43ac89b90592383c41088ed97e60eec6e148958f3e47a464a84c080bf015c02f8889a27a202a0a9c4810e7a41b4615405f80be015c0a992512bbd1f6e42e8ec682a7015c02f9251083a054c3ed81090bf2296c52e8a1d299229843528bdd13aa22544448a58912b2ee432e865b2132587cb0d92e12c3122263938fca910b29cc3998a3482a7015c02f9251153e0a3431f8a57143a28c4a648a6110d219d41e88153213d21365678a390e7e29f23edc05f24a2015caef805f10b6107482e870580ae202a31ecf8313bd16d6b5a89d489db280c729869f1851017e02f805714b6297452f938b0e5a2b740e7880b10e222344448a5b0e5a2974352863c894742342bf8e35200e12c425142358b4e3a644ac8c15096615dc40c405f90b6017c52f8739191e296202fca5d14be017c11a885b00ae2a7c31f86d314ae281c50e908d191e0c1452c8e73269a44e4600848109da27bc21092cd230626e47ac804120d913b61ad82f907be405c42a8331200241b488c8f988947433433c405f94be015c31f805f0992128c2768a9f0e0a290c52d8a5714ba281c4ea8a1d0d4a0bcc1b383b922d23ab418b85a90b4e29842da8ee12be219cc3af857d1d6e26e2382c4a30e0a1cb452d470593aa297420e84a314b64e2c50e86a515ba2b1453088711112073c31e46d380ae290a31ec81b0ee616de15d964689db2a7c5508a5f13aa29745218a5909bf2ff47c48c010902296c52b938b143a318440c908d0aee255a251c2351012216c02f8057094647a40e781f9195e2a8c4f7833124da281a251ca5f1012216c52189d514ba128c3ac81ef0e321a6c5038a1d05e637a41b383b9269a16dc18b44a3a4ea2962221ca5f071b1ce452c43578eb25ab211ad3cb1711022653a8a7113b23efc4de405f80ae18fc02f8089140e297c50e89d514ba295c1b383b905e6290c518831718be16d48b48a5a83cf28f45f18a8082fb543c52740898cb6216c404805f00ae022445e889907ba0acc9a1817d0d621c84260846f0c2e036c94e417da68655f4b48408982fa0224446887082fb202432d885b0cba36bcaad817d0d621c5c9df8e1282fb196caad885b0cba202402b80210be2216435d84c10e3607e41c681e7218a05f20f3d2ff02f505f6b3b817d06ad022642d8c8f0cb6216c32e8daf00be015c43a876b03de202431f84291f16022415c828304d502263b587230be22a7c15d8233046a47d486296bf14b2465c6c796751485017e02f88092831017e02f885b2831017e20e805f03ce2dfc86882450a06216434d808884ab2ed451c87451511079e42c80570d36426452c8a4317c628c202fc05f083a196c0f3800b16fe1304156871a83cf196c32e8daf00be556c010841d00ae17c40078f5918b61c64b4993bf03f2185c05396851baa592c933967702fb290c50e8973186e5a2c89c405f80ae50fc02f888510e1017e32e865b00be36bc57f876280bf017c43a40899636297202fc41d2a66003c02f841d085203c436986170766)) (q (ReplayFast.packedGroup 6 0x19a402b85f9149e286c4f6835b10d6416c4328ebd26c22b2429a853717fa292492b8a2f26121d1465289b6931f1974a3d47fbad3600fa36cc0111146298232ec0110ca6202432e86d90b420c4c52f46d994ba1b6400886530ff6296c4c6c0110ca62eda407c2b1075d20263d68a608ff7216c40488968f5b439400846d98022228c45586d90cbb004432990048ad7217432e8cb089bf1fec3ed44c78eb6166a251c7ad108d0ea64328a50871b1ac43a78716844307ac7fe41d5942a530c43241959d9e2cac432401180ae004440540bd8fa20e32047c8a90441017e0ca81fa8023017c05e8d67017a118402b8a43017a017c0e58a5f0022075426f8a5b0e5a319c01f842310ba227c3e183a900b2287452b8a590d3a44a437a81cf095a0d341a3808f013a509c2f9899d234a2f5479084f713aa4bf41bd89b883ab02f42308a5900be02f41d48a57002200fc4f780570396297c0ea8a5b00b2281c17c8a43227a28741ad83df1972421c87884c7094628c45c4861089471ce464186f3182907560e58a5f0e72281c17c885b19ee1ff435c83dd082a43c450e835b1972073c390871909821d644dc898d059207541dd84a31041137e9788cf687530ea405e439d90ba106c8179523007d091e8c8818f040504864f7835513a903e642d87f31152225a05ec057101644f4090885d0022017c05e8a5f20722bf497840bd82422174195824700ae2a7c008805f102e02f402c8a4314ae287452e938b14b6281c58d872d13aa222456e839d0a8e03e4420889f07ba0cfc4dc82c91eea4c7c1b884a39f7a46fa07cc72d14ba2224352881714b24d3489c84812c9a44647cc80f8873b21744079195007d03e642a830105fe3b9418082ff1186245c3b98249073a383c0f040bd902e048442e82470022017c02b902708361f0c87a880f0ad6158407c89d51486295c50e8a5d14b61cb45a581cf22e20d340478f21133a0e0c05e80c12ac226e497e84ff2ae613e207cc3af076203c407c8b7f280a065411ac28104cd0486090925114bd048652e8817048e015c0908a4314ae281c4f7938b14b60be43968b2919ea08d46304121902e091c02b8a9f0022290c52b89ef143a4e2c52d835b0e5a1a948c489b918c22b740e781df111251ec2a384a313aa04840e183270642016c1c4899d02b602b40498ab9246a39142df41218e5a318440b8a59269a44e461b848123ba0482251ca1d102e4e2c52d872d14ae015c521888919ea1a948c489b906b6004402f82f11cd6137c7428a5900ae290c1ad811f07d22fcc01f8c970576024c098899d094628c43af8dc515e606dc5644889858e206a1c6c1df2251091e008805f10b6091c452889b16d65072123c05f18de297c50e82471aea0e322dac85b156207c414992e716250a4e0f880e0848f0e34008805f048e0dcc1b383710b6a108c14989df131e270a149c34f00ae0a4c444898f137e448c89c498f98a600fa444cdd5007e276c5c28c3713a116d61a7885b113e201c01f85b5259a0d2404e898e8b6b375461a8990852729244e989b72272067494b424780ae0e34444805f18de216c00885f90b6a00fc211889f0f86281c5218293048e29d453f8c5b13be4b344e18ef9134a14ee04e853a848f047c52b82470e722ff440c8b09161e15dc7e482491d45091e2118c8f13b64b341234c8f85e60ee47028f1b186a26fa149c423023e0a4c52e4c5b94124f544e189a5186b07c4973429390b6227c3e18a5705264b3444a8b75986a26e2149ca5913aa1ce41798e6b052516d602b838d1112017c637885b100e227c1ee8a07148616d46298a5d048f225452c8e73269a26e489c8c0109020b2412381a116e9314e96592972cba06d4874800e8b6b297452c8c370b6a28c45c2c1f125d52dd67de9456871b22241c6805f0022216cad2803f2d3a184a1c6c05f18de297c4448a5d071a2872559c2f904f92a8e1ad89ee871b004402f885b2b4a00fc08f838d060a17e45ba87c314b21ce489c8bfd1032295c40d8cd70aee09dc16088e9119a24444b281ad1f92060c3ba438d80ae017c42d95a50022290c5ba87c3007e047c4ea8a1d154632bc7358ab32006295c1c68819207e206a559cab3170a1ce41498c4194220f7c4fc4b85970a27d2149c8191f12206c1498dc296eb216c008805f16ea227a444c85b191e22225d9c7450e8e26d2444c05f18de222452f4ac1a0021b2a476c24d0eed222602f888911da004452c939f14ba2ff423b8ac10d3e03e430c83b50a0609143bb4ac1a9a64afc5604aeb833a016c1934ac38d7a07acb2848ed80ae017c6378a43269a59d452c48ad912a310454048958e8e3c8a444c85b00be227c40380112d891dfe4ab8a810e7e28f2382ca47158629c2378ca050bb2282a008c0110e09173e1df8e8a844f1ac48f6401180be314c92886f1100a015c113805917662a8454f8a4314ae297c503913d143a481c4f78a5914b60d6c1ef82f906660cc447690d31112073ca0d89b90d3a2bac15488950efe22b45c48a310afe320c24384d918521bcc008819d0b9d2e265ea91a515da474c27b477f8efe184244ac895110e21c2575c8050c225a8c28c8cd2912b201444f82af112923b61ef82f9283626e434e835b007200f4360927d2426040465186cb17c612248008aeb220e2372444c03d1112131a113c05f24a2) (ReplayFast.packedGroup 6 0x1dc56482412322063c00781c3037e12e4236930d005d20f6564801b0eb212f427f8587005e19960df82df23211986031809900360e2c06a8085175e210227cc0630132094c0a5801b07160354042805b175e18fc27c8dc90eb2309c54f883d14da19d45328a5089f30264129816900362ebc07d444b836a4ba401f40638132094c0b4801b0716035403b808515922ebc58d800f00c6112c27c802f037e0b7c8c894050eb230d407d444b897203ee33080110cc9018e00d838b0132035403b808515922c6c007825302d230fc25d84b9007e0b647b3806301f6463c1598ba480c700449088063037e57fa07dc09900360e2c06a8077010a2b2458d800f04a605a425c803f1ece0b645d780fb08262d9c22584071b9a324c11c8df1033a2b6207dc09904a6006c1c580d500ee02145648b1b001e05a425c803f1ece0b6423884bb01f622949ac4c3f80360e2c04c80d500ee02145648b1b001e2ebc27c802f037e3d6a27cc48f09fa13e43b085872bea21d261ac03d0abe080c27c8273091e00ba564c38b010202de0b78d52816b09cc017409980360e2c05b8ac90132026c61a8c3f010202d458d9405234606fc116802f089a123c96c84b91ac930fe85c8099813230d60429486813302dc1c5801b0132431405a8322984f00440314099959202dc1c5809902d2354c0408143089a08b49aa4b7f907a290c536d30f14da16fa41ec83d14f12c6e0da935495932c6c05b838b00362b2401d809d02d2574c8a68b7f001a46625bfc0b707162b240b48d530102453458d809d003600ec7bf91a316fe57fc27e81bf08de00bc2c98541284e21d44204ac987160c8c58d80b70716006c03b8081016a2b248d18b7f09fa12e401f80a718130b64b194b7fa346123c01782df16fd2c6e05b838b00361d649858bf3181200fc25e8b1b09fe13f4042807723461584249846d16de029a604c7590716006c98580b70132050c0b4800f1aa612ec04084ff09fa14fc601d363005d2fce0f782d904812ede25e8b898b0e13ea5c2d4b10ebe574a05bc0b7112129b6532861b14d92dfe5958241089a0d041014b2b807a00e416c824116ce113258dc38b0036354c27f84fd02de14fc579d307005d2b669f98058959f44e452f4acba9be298a564c0a7131b06d40f4823e91230e2c191484194c220f65328864904729945304809813205a4680405d86da0bdc02e47ad9856068c7c4869f10ca219c80a830907ae215446e8e2f1d791b6635887510dc91b4e0ce95af0d361b3234bc5610ada1a5a329c2e7054a0aa41d745cf86460c8404391fe8ad721c441288748a93279c75789ca824704940918332884b297c31f8f0f01950a3e9d1935682a715243b840cdacd63b6a065c01114c501660b28a9280af294ca8d8a848023033400886531ace033414781530022194c02b80cb14be1fb441e4057819a0a3c0a9856b10120044329839d2c0e01643d6805714be1fb444b889d10ae40741e28ef529b22d9c2128613055e0aa4077884b21a61664999819b159e06745908c56878b1e746bc884482a7033414787ad0022194c1ce856b2c0e17e440481530b9e215c06586d910822244369803f1dea09bc4c688230e5a32bc08f87c30eda17e44f7812113aa065467a83c5062e442c47f891d1d6613ca4c6c0110ca63bd40b680cb073a015c229845105be0a1413f8287064e0e1c9988ad9234656540a448a3838a1b9a420c0110ca617e4b0387ad0ad6054c065883dab5a00fa36cd607140d173e2fc80112c0e1eb436c856b02a6466c2e746d98f5a581c21885f902a615ae0e9856a873b216c650428f819a2b2c00888ab143a0334147839d140e43e436c47fb900a481a1cec0110ca6327c1ce428f819a004445588a32c0e17e40a9c76d14c227bc50e815306b6281c1df83df1d9e32e4601886b07460e940c4804b051d19763a98f7682a70be450341099802054c6c740cd94ba03340088653107a0424b4d805910821fec0088653108242744f7883d02125a6c52d86a5019a20249c59435231226e41c2865c9083033457947fb8ff2592444e465d807600443298c3f0645042652e883d0cba04242b587fb007e296c4f78a1d0d4a3024ad687c3108246244dc4841807e00440b6841505ca114a3fdc65d0212004442d85cf807e1be450e41099012033441e865d021215ae2b5803e8213281c4f782f907be004432985ce819b297432e8809107a03343fd8c27007e297c0088653021216443fc884310960a1c34a86110c26045ca5740cd8022194c613803f019a287420588411139033661387fb019a00fa1d6c85d0836226a066c431184e00443298ac526c22b24066889d0c26263430880f1075a27742ad851123ce1a5434781b929d205da066c0110ca6159c2b08c8b0d2a1a3c06680c7064627523fdcc270ff520f641e801111562bce2d08808931f26cc1ba8996907b297441e8011114e296c4c68a5e907b29740088653131e201c813885b0a8e00ec1cb88ab114e202432e86690bf22bcc50e8a5f10ce0f3c41e89d514b22c6c9b08ac924ae06f44dc8bb3064e0c8465283930ae253a406286909637197401d936115921af440380110ca6216c44f8ac303d606d43ac819b1fbe0eb462a483d958a2194433869f0e7244e461b8d8f1e1220f2579c8070022194c42d889f07ba409c01d88ab114e))) (q (q (ReplayFast.packedGroup 6 0xc8484981b5001e1aec6788475003e12fc6f88bf3007e5504458816d239611426fac75705ca08ea483d2d9259901fe23685430a7a0e14191832100fe06d400786bb08ea241c6f8c70710b1241e236854318fa0e14849853d0d7633c42e48323064211d400f8bf3097e00fc6f887b715d2047c2ea819d00b610c42fb866910b2217c38a806104820aec531877f14b22984518899d13de297c52a88650da20d8488288210c562d8c26888e50166241c0b04df1aade17da236c3851b7a11b26eac03b160e113422788b102f1372e4328a989b931fac35c879b108e371629c878c9b7f03ac30b4daf8c4a294a6d4c79b0b2e210a6cbc40908a5364e0ba85ef04a5362642f81f10eae35da6c1c6950d2616642fa4b0b8d721fd4454885b073a452c2b294f725322c2a6bec4bd1b4d35e629a8ca49aef1ae47a14d67802229521b4c99d137228c4521836914b1359645596989aa3292439c8a4e81eb371407a4d1784fe0ba2680cd89140d335e043802e8aeb0be440c881b0aea34241f88fd11571334e512873513652ebe2f7801b175d32f60c781fa9973068c0009067062a04446fa44218842108c68b803e996321ec150887e969f0e2c5a74cab8ebe2de2650c03f0cae467264fd5f9149d226e92a88990ada226a64ac5430b91324e2438998991f17242e685431535322e92f83ae8bc7056c2f1867a99073f3456f4c5b834e3f1262bce150b79135600984d498ab2dec3f085550df5314e42d8c3f8ea61ac438e42eb850e0baa61ccfdb020530d613f823c981f236c43e887b07f6191c4724c039cfe057433a4baf8b321d8427f4ba585ca1d846714b89810605c40684b858b26360a5bfc5d50b912df6014825b24252dde29f869496bb294c3178a9896a71994b3f87f7197901a603485be96674ae42264b15810e42924b9c5070fb21dc21dec3bd12e52bb6916803e959f295c530861f14a92b26191805325790cde9e089fc8413082419b4a6d94c62996008852e91230ed41d7813f1fe114be9878a42872b3a04297839490e72d745034837a0121704409ca3f090e2a0a404c99d14ae30e450e47139456189450d4665acfe2f02330c03d05cd13e607393de88db51cc017444b838a00ba16cc18f1c010af625784b11575055e310815685672924533861b14e10a0626e84c082ab10e421d82bd02a9091e0a280fa84071ac45b78ab1081e2c5204cc4bb092613ea046c02f16862df2031c01b07162fcc02c82e5262e464401f816900c600a414482812d72115ca5a8143082a22bc45985ed019e02340a383dd27e235f46e6887e80c7006c02c82e507164c5c8c881eb00c605a401781cd0132541c25d849309f6115c41b86d881330e2c03a880880c700ac0168595039a12743dc871309f501661c5801b01322ebc02c875917e64c2c101802f00c60b9498b9191048e00fc0b480cf00ee13e425d9506848f16545db87f50a86211a031c38b00c601dc1914063975e080c01780590716006c3ac930b08da3c1c02c838b00361d64985800f00c6006c02c87590bda17bc63e8aed045b1aec678420380b21d643324059975e018c2f685ef01320e2c00d82470cc2080c3af84ef09ce0164579802f00ee031c0df82731636300c94b954e80b30e2c1918c27071601dc0638b1b001e08b416c8f67089a0acc15b82af080e104c11c8dcd033a016435f9212845b01dc58d800f018e309c1c5844b10e60c846138a651b9a00ec409802d033a08b4226840900b22b3428b92a680b301645678a7d2a923b6a439c0771636031c016838b01fa53a4116844d071608b422b88a5085e56eca97444ba80a08b410e844d1666103c42b8b53007d080e1238baf00c617b404c838b0036080c16f82d9005e224403b80c71636003c4398c3b089653a410b8a6526b2103c1a24a65914a1054228420387160c8c5d79191037e00bc0da838b003609040318077018e541c5958203089521ce2a088748cc30e2c271c2e510e5112e247803f09722e22123c24700b62242123c0630bda17bc2ea838b0036091c256844b170a1984172918f039e296c6618a588897018c12384e309ba139c2f685ef0baa0e2c00d8077018e29942258ac9036a003c25c803f040629b41204203842e2dfc1014ac98bda17bc2ea8a6d2321112e0e191790dd230ec007424785aa018c44880c700ee2ebc5d2844b007a17b42f785d501320e2c00d8ac914da09041239191031e2ddc27c88b5181d2ebe04c838b010205bc6804ba5871633ac01c80630bda17bc2ea8ac914da091c5bfc40f191929b61728660848f0e2c00d82470481112e03185ed0bde17541c5801b089601dc01f8b8515e60b645368ac9984e2dfa536c241231a19842ca88470a8613ea330cb7f00222b2a225c44b0cc2309c01f8a6580360e2c595466180c617b42f785d516fd13e61c5801b04d213e4017444b80360e2c22580630bda17bc2ea80c7170a2bcc5bf85ef01f617b400d8c2709f22bb430844f98036165427d846d891e003a031c0990716006c06a8baf15920214031846d09f229944208c270cc12996236809904a605a400d838b0eb220f65f9803e8cc33dfc27e94f90a7e09a401744f98132094c00d838b01aa01dc5d7808500c613e423681690896003c2378611108111b627c8ac90cc211b416f9379005d11b641e809900360e2c06a8085184e) (ReplayFast.packedGroup 6 0x36fe7db8f131a4e384241ac06103e63e1c17c83f518d22b1c7ed8b571a562c546b88a47032b23940ca44f99532552c43e41f38f3e2984ab8943481df18cc570407d989e191c7898d7080c301847c39571205e07cc00780ef00fa184c2e68681106907ce7c387a3296e36fc728803f0d66216427c81f29b7f1e0c6df927ca0970d3c8258ceb1389412e1b88375145255344d350378a6a20627a9c87b1ea621f2030c01100c21e7c3cb86692ae217e47c3810114be40dc5308a6314b6281c39687cd10f615347e6903f9d9e37dc43e5037940a29445298a4b15561f3440c88651d9e4cb2819d17904bf01ec19141f384be004403087972ae21acc43081f3033606f49f744f9836e524a030c7972ae21acc27c80610a3e1e0c819803f03ea00440cd81bd036e4fba819c0610f4647ea030c4f90d6640cca5b8061007d40ce12f968ea05f148424c95d089f340bc00790f10c7e35d4ab8801109f140be7c395710d6603bc30980110c7e216442f84f8a03b294c7bd887ea00b1e7c5304ffd89265aca7fcc1750bde1a425d5c03f0ffe2eaa7f8c85320f50a9e42e8347054e2ec22d9c84f10ca16cc364488187f634ac4404fed90ae0d2c0cb90249fbf0aa495c4fd180fe19727e5c08527fd00ce7788d6f210a1e32018c03100661f9258ec40b08a125360a3966486c725344aa891d11ca23040138b1d0c8a16b41b14f59810a3e4274fca731d3e29ea64ccc991eb13f0e586871a9f3328c452c8a5714ba462c52f4f8bac7e26aa401c80329193d767ae89da94df29bc5294d218d720abc69091412d1d3e0ea67958a9b0b0d241a38d85001207f27bdd44b14a50da61b489d49eef1aecb494f67942e0bcc4f2409f813e003a7aec9d1186e274a7a1c1751166115a79ac75b2c3d3ca626f8bb09e470b7420984549e371134b2182e91e1f0a941d74f0785ba4c625d8c85d17621be49294c939926266a77aca3d14764f346b443bb87c20f8c1dd92c89ddf1ae486041518cea05443394b17801a1adc58b4eeb892e00ba772c6b1038619749fa8b429dbf051c07d4ed3850a0b9a639c6b118e53b2e17388469d8f205c0be88189d6f02041be832280f701ec0074bcb979658c2759c4db265d3ab632b92629d1756541914e818ada03ea2abc44b06411396228845705520ba20e6c569028a00fa04dc1f10eae336494f814323262c347ac86bd0e36026c27292b7003e51240e6823e89cb07c43ab871b245a00fc16d96350aae1394b2088469ce30e0c9724e01801a1af47004e658db61742039c0b10166010c0394e51a3f601822a5c7250f9e152c40c4e358d3a1a8c0f14c83a3aa4434641447f918611fc56f4e338f1e159c3c94e238f1e1e5429e85229c1f0dfc5b84e05882e3fe26f8c03b007a10aa537c61b14dd375618685c29aff3fb41d8413f876a0ebc09f842c8bc715fc2f1435385e20d4a6b8c6491c2105e605f81789a17098c1da47e38fc60fdc43e4c8b91663bba61ac6a71c452f5624f8d0a969306cc61a9484963712ec24884f695b300fc0fa927d10020ae2561d1751467175475c8f4493131b9c37281c5169122fe04385cc915f26ac3e389a48a5f269c2ef8a4e89c70a240e44425a9022a5a045ca430bba28c203bc385290e01dc45788bf290e01dc02d807f00b2014c0458f872c561ae41c2800d097e11bc483916105121f042a08a330f2a138c212806128ce098455f4425833a10942978ad9158617544c48a4295b314bc41185d713120ea2561c1750d2211346bf822b01ad28ce35c871110b126262e09009131122fea43807700fe0164029808b1f0e58ac35c8385117e0c824f8cf1f140926265198a66917f0a240da87c1001e14f423a48afa44e0c82452c409075d138ea119200884b28fc5418a512d7639f2045c02b0052020499187c080a7014c212808b0f4a1e9caa64425870a138a045c385064621c445888a5070a014c408805900fe020403b8b1b21822d0c19082892bc2022c7bc88af084a1842457cc8b01fa00e4b14408ba8ce373404548118d761af43c2c83306451c1e38c96511021014e029887084e726ac1b089fe81171e140b2805680a7022c96592cd2172014c825408b914a01fc4588385011609cc19144f994c60ace43f93f9140d09ce02d95950565022e139808b115e0e141908753051206d427c86112bc214843c1877b117e003a27ccae7084909ce452808b0eb2007c3a988b1115e01fc1c2870906461c1c190827300b656540da82b30c2e184c29e8bd52bc2362c2b28da3005e262427c408b916222bc452807f070a022c42f83231ae60c8402d9595051206d415986170c2614f4af08d8b0aca368c017852109f300fc27c800e856745d42978dcd14c621fc1ee83b1140e512c1fa85bf13e2186c4f9413b93f60d844d3408b95ce022c457838519d655543dd408b805a0acc01e87a51586099c3d985410a7a150c01588b100fe17cc45788a5070a0c8c190959501163de402992df1baa04ec1158500856701fc3d987a50a8214f42a1802d116217cc45288af070a241c159850109ee0c8c1909595036a086c1158ad91ef2216430b826b0e1a37346f582b895b3067401f8d71076a01846e68ad885670e1400f930b17e6099c09dc323064256540ce83b510b2519c34d8dcd0efe1b2c54082b32d7901fe1c2846d0a8614f42a0813b00fe)) (q (ReplayFast.packedGroup 6 0x2c3495d51af915646ba87bc6e90dda1adc35a90f70f714a6e17d962297831d545e082a9167d4a665218d218c36295a215cdf108560adc690504d83e24b341bd92cb232641341915291883e0ec407488f2a51f1c8c3728aa0a507098c12d80f301d2145c017527b807200ec8f2813ea32b18fc1ee8cf69bbf18dc6ef4ee79dce00628c7c85b1969455e4598453109605b4a924af98e5a2be23fcc7610b3232cc5d282e50ff23b8c01f4cb5914e455c65a87f92329223e172838b231d19f6447867ca4eb03b4017526d8bd64ad404192c09e570e2c795526b8506323a933c1c3250d2d863ae8b60a4c70b7c0f49490a2fb21748be52618c8650aa92fc5b310a9496624885c8a36f1ae43cb91b6a4af1ae496b8720a4a73c4416546d38ba211dc36948a38d66228a808d0110ce9309e1c38f4280c31acc0308c2716f148ee432862b0c5223825afc5e916bd48d65af802ea46751743dc5231a4522a32848c5e9212148be06780d30bde0082915c36714394166455885b0ffa489a791cf231d5919f618987f9238a41621cfc39f14b5136e33e84da9e53229c794521f914e227490f91cca44f226493d88968fb721743ed52238c4a2922910c6b32849487e8a285912ac94856234856ea4271d7485b494dad022532746c757216d117e22f8e8ca423176457285bd23023e3a907ce41007d481e39a89c8a40727fc1af89c8a4030c2c7f84af181ee2bc22bbc5770c8219ca8ffc951091947ee372963d0f79309e3a88c269c1b191470651f58d46429a537c5770f922ec2151c2c120320f843e582490545250e34f88e111ba2494463845d16121ddc3e5824c8cb7032c537436b83521d1c1b5865b15a209e47ca96108cb7238446e894311a6196c1ed420190be47f41008348a3cf003436091e6993b32744dc51efa0fa00f423541bb837600ba8f6c5cd010623ca8f4c16d1b2d479e3c787930ace148a8f2d3e1075d478e6509512a3c300f49df51dd807a00e407d9686a3b3108496651d58d761af4a3451d396e2408c49a47498e920b146094e9b9d362a328e7ca390f8a28ea8e5d54b1515470e4f98a7b1d3a2b1a8dfd2d923fa00fa8dbc7eb0f1d46d624086cca36301ec9e34bcd8eb22f328d7c4111ba146a60f983209c9b0fb472651a5a19e3ce64728fe31e71468669a83b2a33f1d645b7519dacf6470c4234b9b815e2e6c64250a18d6e42828cdc4990dd5466643a9197962a2d0a732c3271cca21628cacead2c1e00fa8c5c1c1047946162ff8d98a2ef1f44af447db912e1f6c7564f5982da11426adc3891eb1263600d898d0b3217bc6ad850108d220cc73c80d4a2d320b406a515991660b942cc91ce9a5f18ac69751458b2245128abc8a7196a3ab444b482f82da22cc4178d969d473a8c286504f890e413a8a6c75703e21c6a8a5cb0d16ce1c6a8a2c8a92abd44be4228d5f102941064598b0d20822c3401f82dd108931c617d8c70a25306d46fa51238bde4242889c8b308a2113c0b9911185c600ba883cead113943c63aa858f1085239e45487f30816239a09ed0f1027a0022878d3e3027a002a7fbc8570691136e2e484db277d3b8e0b68d1896f72fac0d586d08093012477147e196f61f847fb442388462262874d193068d439e3ac8c26a1c3213c5f150dda05a058286bc35505e23f6a869c75705ca42dc42388b31a8d43462f585d2a19f19348974fa38d3a215438f830910cd2d3e0ba88b3169d35963638fa299c3206441087d319c11be64558d650df1431e0a180a0a153198ca3450a58e9232920e3c18f038d1cc63988aef10a23122850c6b528d12dae0d18e291ec11be6756885b16d61be401f509f83e2217c1a642958ab20a54472473b8e76069c73e509d85ca22a484cc41106fe113a84ac63900d1423e8868fcd17d62d6c845cfe310f942267eb938f15c13dbe1e581ab1ede2b42843c7d521070fb443e50818e7e30aa83dc649205a19d283cc75304064402839c1110b89417e17b8065063138a642788531c5141764288f9e88ff3a8436586c9034611fa826c6bb0d7a468a825cf87131140be3e2964e899b17ac2e68eb51059132e26584cd0b790dbe53c857f152905561b78154972f46845cb454b8d3a152a220c14108812ec639c8818970717745d849738d4a25ca392c5e11705176e2ed960c81fb1c9491740bd8e4a02f2073c7fd1885003e073800e80eb01d4007405580aa003a020c041001d002e00580fc81ff002c07f40a38016028a004c00901f9028600480a0814f00240534b979382268c51c8a89172e2892706c61b2bd92ec62d28e0c8a67169431185330b791fee01e803901f61fea0e9c8ab03a62ec255ac01b15693f7e08b8d0a9c235a0c54c4ca194b61cc44dc442383a6108c650497193de296c50389b912e228726b8c11b064d20d60de819a83e7115c7ef845080c320d46ba879f14c201840f9879f2ae23e1c4328d71162a3844a614d718f2e3e1c03081f3106a00443cf8865116a0de46b880bf273239461ee84509c2343e499b8a1a96bb2d7453d4835906a0044a104835a00a20d44328d7180c2004453d81f31f0e1e7c58a8b5c906b07cc03095711f0e20d45058be5162a281241ac1f30f2e01843d187a1106a38441b0835f06b6412c0f9879700c20fd47898c6916ae35c4510899f00ee26f241ac79700c220d4708c9fb13e6) (ReplayFast.packedGroup 6 0x476a4c7cd9b131d4cbe0ef83e706614ca61f4812308754b7621c8125087d4b5681183b2816b16442cb88b32ac62cd409c817316ce02d295ec415011d139e69e8d4110863cbc273802f0a2615ba8cec6b1236e1fac8ce526394aa479e3128a42a007153c43388e507a22faa734c3751cd138860ba837d080a11444598f1a9adb0d6c17883172006325c6b688dd008638826cbc2e31b2d461e1788f50a2d32a2c6728a72a2830de42cb859125b2444a89ac2e52b2520e6226883908a13446459875d05ca344485b50e7a19e3d1c472509f93be01ac4d25043aca64502199c0430665409613093869fab05ac04e80d69ebb3d744ef4f91aad22752095c50d1fa90416321887f1962458c303812b1729038e022810501c53e3689a90849ed707a495e4f579f2a1b3279ec48b0d993cb6a58902480bf0ab402f4ebf831e07f26add61511c93226460890c95af019456b4c09a3ee468a5bfc3871ead2c1643a88710f3e2b343d28dbd010e11b4222832721f60eba55ad13d17a6297c5318a5b14623ec452b87cd206102de04180b680a7014c43a44fd86fe07c496e40b7871602da169c3831cf20d2a0d9d22914e5058e4eb8a9f154e17540b181b3217e27520d9c9ef05e20d5475c82d314b23cb40d942d385a61722065ca6129be33940658a5485a713f452d8eb905a6006c248849b28de00bc2e6882d03d61af45a44829897a163c27f44fd9d7229641b1c47724510b4e23b8a590eb220a20d9cc891371058e54f89d7154e17540b181b313aa3ae44dc8a5903520b4c7778a5b1e7a3afa169ca5903521d047398f3d0d9906ce7b5909282c7058c5bf8a9e82f71f146cc964f1cba206c1b18e9682c72a9c0bd876114be1d7c52c82d302c6275c00d8383153e175423b849b092200bc27e882d03d206cc11c827f050e479c9a544fd870603547c892631cf105ee1698a9f13ae2a9c2ea817b03d90b4e4eb8a9f0baa51ba0f6c01b07060b4c0f6803e82f7275c553801b07062a7c2ea94b5013a427c73880d514b63ae40e781e914b220b4248904309f9058e4eb8aa700360e0c54f85d502c6439c0f682d302f600fc2c3c09d15690b4e00d838305a600bc8c38491048207a473c9168848308fc142824085a7126c2c3850083db07b412082d3246905ee55390e70baa2a7c4eb816300360e0c582803f181205ea582c5d5154e275c00d8011153e058c0b48a1d1ab62c1492d416381064b5408b81630c263e3407d4b0590e2575458288baa5ab0e0c6a94295852a10f24c6c76113192f063aa87f317824b52991cd07220d4c868bb8f74a6334e4c2c891e9007d4c4e3e98ab8a61f005446988e8a61b3ffc6e153099a1234328e3c03d007203ea345cb4b14b903460b591c701a10b6635882d90dcd07ce344868b03e50d761ae8aeea37345bc2e846158c7e18546e6488d828e46e2445d1db111622342b753078d66412a981c41b2d522db2980c6b90ffe1e5297ec03d00725a5297cd1c7278d447652c8a1d1372447452e4c1f933a287460f8a30a5e702141c481c306511986b1895db0cc2166a39bca310e6e296a8c5c2872315128e01484a3050a2c62978c17f28d14bae42f87188897112c94352e98b2e1512112c0872142089401752e781060472972c5ed0ba53fde8c1885d1fee227c1a6837b0e1e07f2971c6e3250d0a4639682910f9a4b862a6887a852330b43968291166204cc55c87cd1b32593c4338865022a09d42988ade85231f3440d829118214b3e3e68f1110354b2635a86b710654b163e194330527217c1494b87807a0dfc96c8b86a58706941ea9076a58306d48b05231a4622a12064c723019234b295fc1151d793e0e7c18a7c9f3b003401c82671f394af61319544a56b22a4208889ca55f18343048e2f0c4223726b8c1bd1eb52e4e5c981c30f7235c434a52a784b200ba687cd0f14950846108821304ee54f292dca61158a2752863cc95005d3d7e15d844e9c4f27044df8f5f13891cbe92d8a870e5e28ea696d6c31c4e26fa66bca490bba28da2cec5ef0b392eb61a590c7068d1dbe66b920a884721743f68422809f1cd4544404b85f22b1c63483f51c063eac7ed85591bca00dc027804b124a215466a83ab04ea1dba599c03d160e2cca405c19310661ad40e4428d851a44f41468c3110162eb258ec8a900220e1c59d840b163a34b40b4800b00121e1268bc2a51a2d2eb60088840901701641c381750bde22ac5d684e503e64abc22894011d5a1a4a146cc31051a202c9539217a42e23ca953ca5d00b22f4c14689ef14c64ad49538a5f14ae1f1c616866b10de206295ac84f14be1f1c6b48e4925630f746a68a06a54f0a341c392a700b60c8a953ca9f0b7e290a601ccb1199e300a458c3dd089d21be4dc874714bd0a3614688b110dd0a36618828d1486295486a8a6095e334047ed428d82ea4ad42f7828d254e27bc3348af1007e16343484af1823e2bc450385f905f2298c7d583f51fd50a364f792a702ea19a4531838725620a342fc8a0705f23b0e1fa8fdb1fd5041e1d183ab020e3b0a95ac3870ca2195401f81750c7e27bc5318c69140e4ac62038f23875e0a94226486f80b20e1c0ba886e984316946104bad915605d47918bac90df3c9c43752a7a8b24a9a437c86f255f115c14384e4a54f01644dc512382ea448a94fd46d001e047294ec85f1982)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ef61b989aa80f3098420b80788fb71fcc3ed4e67833a4a1a6eec15921991826957861d0c1108d67de843d16ae433c6ee4191832208d2126ce6704994e1e94d88dc8e6f1cdc4dc53859436186c510537f8efa22422b0c56d0ac21a423c3c78710b1496e92d8a1c995300a4654537d99ca219c4ec83cf144134de69b802e8f031afc3c080ed07692b56284850515a94c86aa387930f1e04fc2b391e49f5b0d9c7d64ddb8f96582a1e6cddb0cea2fac08983cd062d4b76164872d2bd610fc96e81591b864c828a9c7970d661e3c992878d1a8e4c427a7c6c122a506260f081890ee53c867908e45012e0f2c7a75379a0b6333e4729379199e376c5f553799e025682199c047066537962ec85bf1fe216a46f2455786fa3adc2ab404b96ae0be402580011bc94dc685086db064d3cb635b86b110ae4b2473c837d1e594db63a382149f4b213c7d24b6d90ba0df420d8eb716da04f41a4422b91ba3e3c47a822a92fb1a8c13d92d284431af411043bb85923be44be83bb10414dae70a848aa3371ad48cd5039883621744509039104e22629b3c7ed1142226444e884910ae54246e2859a91b7236c3238ab880631924018887a99ef102c67b48db91b621ea838d071020d4d8637b86fb0d4e12ca9adc29d17294d566588c02a68b17b484d5343864e0c8c1c281c890471724411533786f20d1a994cecf211111e67b281a917d601747ca8ad080db228459f40238bba0d9c01183cd1cd601b418e885305ea0bdc2e085bf090e11e408788c1087e243416481aea63340b421e5283829e024c05652759c6e496642a82f71f1e56d42e051b98b4e231a5dec5e717794296009807299030b2472b81a919024292055c5eb23d9010e1a882f108760c5c99480ab0086057c23f8908a1570c9c19181c3297540868109236a137496499b4dc78b32229c5e04cbba4b251d21d1c3df07451a0e1be963b076116de4228683108d0e8e17c83bf1976371c1d181cf0b6d412e2cc875b10953e761c082009dc30f746b44b6185ca2d82709c2f11f5523662cc875b10851aae39a931f0d4a1f8464d8b2718d604cc5ca455184c2096c941803f0a26426c93a45318ee61dd435585310aa223626e2c5411b89104e4598591007e0c4c20982dd2851373620791129b170b941c2844e9aaf4c640b98d3c99e315340814179ab2a24d20b0c12302c104de1bc92d9089a05e409b80392b020d1442f8ebe968b2d14a3a41959e260652086c10d0cf5161e34e87e1211107b62f680b703da05a42c34c53853a42f261fc6cb061f0c3c4334bf185ca3d0a5d3c09311c92afe1f48ab8917b3ab445e4a69a2320bec1984a67a232078a4b7cee117e1129e42e9039094e476a413cd431d0119de24086c725362152293d1071dc64e1211bca8d002229a2117ca6700222a12115c5c1275a01ba0e3c38b00ea033a030c22f0ea21ac45bc8061038e08ac7c3422f8ea21ac45bc81c70f2e127c678877b045d08ae5ea8826838f018424f8c7d1d7217b48bf857904560ec43a886b11d72127c0308c7d22fe2f540e3946d15c63c2ca858a630bda15e430a8b50838f08ac3a886b11d7217b424f806118fa19dc0e3917f0af22f545df84bb19e246e4117821b1992159c1d98c532cc508ae1158061093e31f45ea87510d6219dc0e3917f1d7217b42bc8f0b10b2216c42f90ab045e51b4571808d0c2e1854503896f298108be0308751093e2efc25d91b904361c6a115c7510d623ae42f6849f00c231f433b917f0af22f54785885910b6217c1158ae3011a185c30a8abe845701843a886b116f2127c0e3917f17aa3c2c5df961d28da046c43891b9117608bc115844c838f01845ea849f18fa1d443588f0b0cee2de43d487b9038e216c42f8527046e37345d383b1157f281c55f94c0974f04648bf4abf84d64d0a11bc7510d622de43d481c710b63c2c42f80610f72127c63e8bd50cee08dc8bf863f1b1651b455f8f9d140e503ca6045278ea21ac45bc81c710b6217c3dc8f3b00c22f5424f8c7d1d7217b433b917f28da12ec6788ba72296149c0a38236974f2c1c84d8e12838f1d443588b7900c21ee45ea81c70976209ea36917e838f01843a8849f177e1ac45bc838d187e209c6ab40618ea21ac475c85ed1e16127c5df8061038e06f40c8818f174e4da4709c5d1166715e41da47b38c7e08dc6e641c78ea21ac45bc80610f72127cabd8e1280c31d443588eb90bda007424f8b79237201845a185d128da457c0e3885f15fd071e3a886b11d722de40308b43093e17443cf87b30bda00748dc8f0b177e5704043839112f2046c2bc83b516664f5c292861502c901863a886b1093e01840e3957b209546e6785849f0ea21ac45bc809919e2156cafa41c78ea2127c5df81bd0d622de4b0e85d115c633c4a3440618ea21ac475c85ed003a127c33b8bbf16f2071c7098979001a0184b0e91b880c31d443588f0b093e2de403093450e3612f471153458ffe2164afa871109f54d0e1d7896e86830d048c9518d8f261e3c9fe856723192f5635b8bd4a37b06dc3a991bca66f17242e6849b28ed37f600d823d1bfa07ac01f8e7f905a0342601d07b1cfe2e5259ad07b180504e6172844f166a42dc09c8b0c880700dc201533390b6089a0bdcd9912e614240bd5331aa12129a57ec85d23b6542457e4d9b98de1fcc59f914d0ad2) (q (ReplayFast.packedGroup 6 0x147c52a45118a222952290c52114a9146628c8a54983f3d1460f472f902e1cba1aac3551c2539a63cb919c82730e1409c42d9801a0b625a9c3811e351cf601e8b52894b4a5425241098e7a0422711c8a12661383e1e395b098f30e5c63c4dab90be495a6bec7552539136e2af84da9a8f217ca1b4d0386ce3dba654c5df21290a062348280978f17a491a4b6d8eba2f1a008c01116d9319e3a58e68977b0dd45de435986b24a0a631c74b1e611676452927a89ef167427b498d86fa26325d5c6b917552f361c48ee480c71d640314bc5881a2f125c4d2d91f3902de2f680b690531d544144b858d623f42585c75923b113f63ac84fc8ff322a43fc4af391563b8a577c3792b012bb63fa90f0959f1d447fe4a1f90be46ea50ac7f51af910863ac842092e31d7caf948a3870a2bca04cc7510131224e2f48b84910f17ac5c442038ea6080a436c7611a05215e35c968e875b319c1d6455184c61542420c7f326651e8e3d188a2906b1adc41a482b811e298a32ec6b10cb9209e2348eb29047124c7a64619803617bc7ea86188fdb2c34070461983e2006c30c424180361d64120470f98be1c9431a86331eca32c48168de28c23184452a46198eb20904b1a8aec894f186452a43ad91420eb4253424183e22f34120902b19b103863ab81f110be45340708b6f08e2026a380c72d0ded195ead58a948c0f00bc03d934286c70d8c2e443a3847a0e2c00f439da1aa290a157d0430e2d072e6728a0a832f215461a8aef0b5a23047cb417799ca295a047c1cb011d03e642a80bb85e227ba047c08f215d029e454808f0fda216c07c8b0b254603ea047c08f143a1fb40538197114e023c15780bb255e2cfc1ce83a3142a27f41ef817687471fb405d92af0746065c4f743a3914e441c1ad83a3140d0e764539107151627dc5128a0f06b60e8a157c8a710e102ee05d82af231e296a157c0bb0fda229c047819724aa296c00886b9073a051c7568b67055e3ebcb47846f1c4502ee0538197114e023c1ee80bb274221c40bb44e78ec2318a211c761003617bc7bf4177802205dc52a441593de0d6c50e4177882a05dc52c441590a629845038a1d077e21a430083a482ef1a74063cd0110a902ee04787ed114e065c053803b0cae16447c0868f0d2a105405d81770bea47c401585d124163bc490a40bb8fda229c32b889710ae023c0cb8f8102e202ec0638d9f1a7a36ac45e851d278d105601d85ef014a05dcac291f11fbe4f1c28e84b90add023e45387ed244e023c20a8893239a108c235c5910d1e322c2734441941a26844fa8a1f137d108e220808f0df247342c887ed114e489c44980a70ece108c4214441811e47342c887ed114e489c44982e5228a108e6458d3c811f229c3f6808f220e490c90e4199873e2152053c7ed0f2e029c45381990846023c883865908264902211c7ed014e229c0cc92270f2e224c90f4199814e229c35987ed0f2e1e340cc8011262216442358423272e00fc20f94428847029c45387ed0f2e0664359878d002223642118197255e181c3ae8970814f029c22081990fda1e5c7a786b30f1a154459d4441839600444208b8d03321fb43cb80a71e9e1acc3c6855122a6221c1d840a7814e110435987ed0f2e1e340cc80110c0e1d3c3ae8701011e3aec1ee93388e031acc3f687970f1a00440cc870120fa1bac303875d0e9e029c9af95dc8e031acc3f687970f1a00440cc86070eb6351c05385f7007a0abc152924108d64d9c53088232949181e3cb86b30c0d029e35987ed0f2e1e340cc8011014e1d6c303c6e723de38ea053c6b30fda1e5c3c681991a8e029c42382a520fa1b9a053c6b30fda1e5c3c68d47088206643ae80210c0e023c4548ebb24824af47978ef7109241f413284470dd6029c06b93ed0b8e033a303c7ed0d661e5c3c68d4703324c44450941500222b3a220c6b30fda1e5c3c68199002215948e3846b1055108e42d838d0e9e410a0ccc7972441065e4538422827b217409e803d23ca0ab48b8819706fa4c0a0cbc13d10ba106c0cb947d0761065e09e80b910da00f48f282b1204e471c0cb88ab1f2256220cbc03d207a0ac48f2413d8022106c0cb813d10ba06641d7425d9ee61dccac6413d827a0eba0cbc0b908362174008834d032e07c40f483b104ba110460d8ca90015097620d885d06920d340f48607043e438c65a87011a86209c12e80fa8e0321747078cb508360d241bd834d03e202e40088a55204e4df454190211515065e20d885d069a33f40cb841b0c0f34d41d7419790ba106c1a680b9002229544368859032e0ec40fe87010d761c3c68d8055204e00fc756855f0c0e226485c93652b123394044460791ce591442345618b2613ea05cc41b10ba02e41a68cfd1ed20ab42b0950b03f9158605c841b10ba0d24530837b1c1e3e4212ec55f108d02e620d83af08360ec4008841b017204f41589027238e02e400893e301b6106c09e82b1207a409c31f8a6114aa21dc33f8eb514da498c303413d8762099c014813c8173106c1d7825d215e3ab4813841b19fa45c49cd809d017203042b0803ea737106c67e939590ba4c0a857ca6100222b3c432421d843a08c48b8478790ae1b0435f80f30f0d40863e1885d204122f63c785510f19226644c88bd113d40f642e903c8fcf42bc3f352af914e4c8a866c8a70d29) (ReplayFast.packedGroup 6 0x21d43098611257a23cc3d3851f0a421dec075811914d6323c01f85d109ba13bc9cc81f50e354af6281956b00c2296452f966114b93f7e28f8610868f101442f81f7068e0d341c080a09b3f16446cf8b111fbe159434a5289801a367c588802b0a45462e006803d2162099a63ec0870cba1d4c63e84a1093200bca3481eb2315142eaa685f50d31111e0b984472c0108ee3bb87730fba142a11cc23904761d8400f4d6ba51251a2360c6c10d7e35aa3c9c5190f250eae71286290b5a180446e88c704960eaa957caaf20c2544401f92a381ee0ec2950c0f1253e367c7094c43a1a6310a94fc5210d7e1e32643c6bd190d46f628c94d698eb2abc28c92090c2e18440a091bc9283147ca8846318c6218b44a048058d6231d215ec261100a1e3a0efccf50dee1bd40ef82bca4a71ac4929861127da1b927a9d1051ea506de0db81eb04754a763598175230a54449b1928382ea4a0428c8075005d4a06a32803f0caa184293ec0350c9d49ee83086b91e9e1e3428f85212a22347a932c7d52625498e8828d29262621ea557c6b90ffe2aba92ad2550f19094e0ba85ef04a5495e3c6966f24ab14640175253a1c60a648f4497d8d9225f4368522187f60ff46f1430f861e1b428dec03f24fa215a165c7d50595364e0b780749aa7006c0ba85ef1b264314a5a81450d22164c9b187c080eb03c4685811d00ea148430b4bb984f234341688c0d090a24a43518bb90da1208e2bf903110421f5443286350c66343413c886684a7006c6a98253237a468c25d8822a16f1ee40b788389abf22a417290b71abe511a90fc5110c2148560788612a30b147c8bfc6510c21052e1ee857f0e7e3a3c392814b089a0aec4104b358c86187c59a4e9b8a3218422d4c7c7103515563e6872d0dea215462785a70b52155432481da955f147c3c648d1a27248a40d181ab02f754c40bd46e981e2185a252c061093e3c2c182922088b3494c5ea918522fe48546558b4328da116424f875f0dd20674557805b00c23b2478582051d3627544eb84c906320bc417a82f71186234400c84a52306488274dd25317aa46148bf921519562d0ca3684590202127c3af86e9033a2abc02d80611e16218c218913d13aa0c7418c885105e60bd417b88c7127e0f6c13a921f15263a6c3b952539d921d7c24f9215155e490e90989d4a42b46148bf8bd50d6a51b4932518580c248548c28a6314c248d652d8a5f244f0a4452e522194c6487e3d9942aa42b1d7c24f8aaf23df42842e851859ace298490a91ef14ba297c8c28864a42b01847859168a3df27545308d67242a27bc09e91eea42b0bc4940521386da26728f7c8650c3e3c2ca204e9b9d362a5a8f4ce130c250aa615482b70b6d4766871929e9da72c348248a1f007e16447698846a14f429c60551bb996246925b0c16d1619159e45985910ace322ca96484991662d8215ac2dd056a21228cec74f20810ac616e82b11091459e459865502da360a878c5910ca21a52877c39108a13bae32886909c871d3c7e14df581e20b5e7758e1284ff09fc16b813e9a3b54ec01f4c778b3231da666c8b305ca47a265bc0eb094d11be2378e42978718fc3094b918eba2e42589c8b305c60b740178ead178508f645991350eba0b94909801f225e0ad411e4ab1997a1c6a403cf352c364a82149c6b110b61d4c14c829303e22ac4372880708d22c4c8ed809f0699071e0b781c68e0f217c0f8870687470b941d18df48fef1d4c35887f703de0b6c38d8847104e1b92407c75d225e211415b880e85b312742499033089503ce0308f3b0e9e438c0798e6105b210242038b0d197a3f0c95b8ccd0892210a16cc74f1cc2347487186b122e60ec4076898881e739843a786b1080a217c97e82d903220ecc07980ed161a5a54017838d0aba128a14cc6b7196d093614c824ca1c71ad424c86e4a15f2d6c5934b9183862e449b886eca12b384c9e350439c26185a815d19920430c8c1908ffdab2a3e027ead19b28d13f4660390fe9f3b15e48b34f978a0618427c8c00b001220ca7c0c3b5279206427bfcb5715713dbe01c81910b393d361d783b12b2a0c8c193837b21f52cbe3088b2f0c2d3cc635e86bb10593b8e71788dc9bbb3d14912808a97672ecc4e2874b14790f8e1be8810874f22f41d843a58c3a3b8a1d0c85310a21ddc1d0860a84e317846ee8c1283b712cc4ac895d1186076c4664197865e1c9c590833103ba40040cb414d8c3630ca093c3e301be0e9c1d28439087609c41258853060205340938ad50c193cb6352901926391f6635287d916593c6e1e88ade9def1b94375875f12f13b9686a89d29dc7188482b4ddd8afe19e470b8ddc86970c141b695cb1d5e26a219dc7551d66217c1a5834706761aeca8e4eb390be1af40fb90e882e305c43484e6984c24792168d25305a10a9e1bc82a699730bd465c4e1ba52643ba6cdc6351c3535963a78e6882731d5c09c4b5390a2359252ac40516a520de2d288369013275c40448bd9e9e22f21a0c8a11b350cee19d83408ccf1ad479645f98bf2199a004c5f90011002e2fc800a81ff17e407f45238bf2148a294c5f90a51197e2fc865e8c2f185c52a46138c262952709d39d14a929ae5358a548a37146c52a460f8c1e2952075c0eb14a903c60788a5481ef03dc52a45158a2a295232ac65514a919463288a548a3f))) (q (q (ReplayFast.packedGroup 6 0x45bc6bf40ab805e0a0c1da91e50b3a15e4905800b2751010e87280ab008617ac2e680830f5e2c92055c4eb0156010a23fcef30c21010e7938042872b4bf47be8874808713ac23080b309d611fc2f481210cd21b0c1ca8a5f14b2267439c89d5143a27bc5038d0307722d5402146c38b9a167e2bc88f31a1600a484d447f9e4e11fa2b5cc81139111fe27584610efe02cc275856b11e6298c08094f314b2267452f887f10fa275450e89ef0c9a49946818c97012211fa2b9c4291f1915ae275846109d621c4479856b14c6334431f8613023218422b5c6e901e23bc42afd2ed0c25150672785d089d74e9450e424d849a2c3a238ca71141627cc5598a74877722b45858aa0846315cc3208678840f527c5314193a50a298a0c7c6b914b505065128a8914e6283c4e083bb134502ce0a080b311e6021c43a879908c2174423b832715d2067455086d114b1050605988f3010e21d43cc8871028222ec2f485cc82f7309498040b38282063c92891990166021497286c28167063c8cc817b01660c8c1bd832710ea138c0c99182832f1b2cb13417b8166063c8cc9251028221d42e8849b04621eea059c18f10ea46649288197040e11c4b138a1d031e46648728197055a081c7b9925115424cc4365885d10b213ac3b2801d028213242af80b30f76150461d946902fe26e40d3817a81672a84275876500b6132413780b325e205ea2afc9a5151e270c1dd8a1082f73dcc55086c91ace16c40bd8a5f14b64e2cb26417b938205ec4e240b3805a09bc00e89d71ace13240068c3b0ae2167c6d0803b007a157c0ad91f71fee19ec05983dd0c3a188452f8ef91dcd13ae53a8a2114e626f49c08a7688e321d4103887124a20dec2758d6b23061eecaf0847121ea15044454207a3aa460a0cbc18f233249440cb8393115a29641038f732249081e8ea915f031d065e0c78141233227bc92884c9266216c410282071ace0c147b98aa114b21b2c50e8a5d0ad6297c52d8a0715ba0be40cb456b9ee62a8450e8a5d0d920c142b583dd14d240040d6891312a63a5c752456b8e160eba103d1d522bd063e0c79495028106e643d81b38c86295a0c7c141037235640c78831260621d42b5924b0f62306c1938323033a0dec27191210326174423b92eb1ee648e40d992310d96081ca714c1b8b9a174424884dd064e0c8c1c981b504321c6c4308c1a90633564ae0418f828206e46ac930310e221d45a685cd0ba222ec418882508ee124426e8327033a393c0788a6b036a063c38d8f73247248c436594d49c9f185c72786129ab317a47858cbb0ba649c424d8f2725f9095e12b96690b3a00220dcc08703722d32662d4ab24dd305e9d18a1c969b4d9443a41b983723c9c147d3e914c506e60a085e91976021c0dc8bc704ae59a42ce91e52b0a00242c68eea837321d48cb8f27028217a465d8087178e003401681b904ae59a42ce813f001200f42928e5b0b92184423b863f051d065e0cb8c1691af107c005452d957a330a13bca7b14423a7c5cf89f284630c9c0df8d58840f190c5314141828223cc043820721ca459410390e52a820504230820708ee235c2309396840f050423088750f3223cc043802b10e222ec103832706460dec271800d2415081e0a0846110ea21c43cc88bb25b623cc0438029020200ac9988305198a17342e8920b0d1a19fc8658ef108d20474308820710b208c4430420781b611dc3bf839514be03fc01c826529c21f0c76d89ef103620643688a6910e609dc364820725a6213c29685350c1508c62e783271ab20864118937f0e3505060a09251233243945a6934c9a6b06747b9935288e7069c365414190ea21c49b392250282459498e88ba8283298c50e936702823c9c2398c2394ba297c8798a0688e721d48cb8f2725fe4a5c23990850ba251a46118a5d14be296c9c089b89847217ca814473801a3de400580391a6a16720a0c875232e3c9c97f88711846050484285d125da2cbca3486130a7a443c01d8524828311cc3088617028245aa239c50308e6216442f8f73286655ac3b8900c984721d48cb8f2725fe21c494b876b25de42142e892ed28d218445818f19075e308caab52ef90ea465c79392ff10e200347bc93a923ca4bbc14186110cfe323a9d4c51b22fd4d9e9b38a1d1e4e4e9653193a394ba27bc8768a5ea6cf4c0c43a887111761ebc04391650f624d9a0d9c1b314e14c0e438925d11754b9604292e499cf339c1d75297a1ca0dec2759297036a0c8c6b5952f1ede002c981539f968a00ba156d3951ed2106c67e82ad1a693316479808719894e7607387fd055d4e6e6c390a9064d4e5e42d808524a245448148bc9224238063b58e0103914d9e04290bf0ba2421400695b3039253a287ac85d069247dc87a8145113d26664cc837314314d9643887af11754cc69989338a6bf091c3095339943a4cce1b9899ca663489420a52e589364b9298ec0870f5d1d8e00f876304852eb60f48baca6271454a345303810e51cc43a88711ad600bc29e849525da184279bc1750bd63cda596cac515311f3e34e87cf165935b60fb8bac80e30ccc0384abf8c8a2ae21f3c3e7157d0d9e1b38fff1ad94bf63dd887481d703ac43f422d892208b295ed4090c2d13be47980f10dd215940fad511076103ae59c863f0c22184c0758e7b023323cc230959e81d7) (ReplayFast.packedGroup 6 0xb3602484610092030c1ca83cd10ea49441cb83a5147228f451d8bb5239e1a9457c857d11120b3456e43a5a4a2505a1cac0c32a160122166cb430ee6040475542a3900a550a138c2f5285d030e024925d018509460ad85e3074a10fa06fc0df2b9104a61f08f1c817b230c46092dd28b5012652c8a1d017a0cac15180b3008642b4094839513aa359c128876d011e2a8413882cd073e0122166c129140d066634e85e1182a1f440cc42719922282c5398a771f5a0ee45048bed0d3a30d4af58de9034616b471788c31242245c27981e101be45dc91b42519ee6295c503804993aa0ee472c82f31ace16c442a8fad17da0c5c2d685ab034638bc46488f7009224ac02d83b91cde0b3421d83e111d219044b785d50b9902f605e8a1c833315fc60687cf04e101260ac8048817b04a40598caf05460e544ea8d6704a21db40478a5f140e0ee45f68199034638bc52d89ef124202f41ef8f2484a302cc1ca89d50252010c8568d6724a20942118c08f14bd06362bf815b2c2a08c40c642a385462ba41ca45238ac6148a151ca590a5a02cc094839513aa0a8c1a08a1d2d6a281a151c0b3008604a41ca89d51ace42b450e8a57140e38c452f8e7314ba2fb473783b910aa0a8c53786888a5b02cc1ca89d5008642b40948d6706ce094452c436790b6228459f8c6f11363b7a128ca1d14ae281c52f8a5d13de29bc737825084e32fe433d86790c4209c20c6c18d0cf209c656f8abe831b18847d041578c8a19041b34129831a13241ca9251072e02cc4ea8d67008616c4856816304e2295c50e8a590a5a2ba452d839f24a2297c39c8d030992359c2d8855313de217420d86631a764d144ce81570e16237447d89510252215461a87651c5d04a60ad85b110a62fec23b8e970ba2183402d81290159154e39c8d0305e24cbc42a8c350aa6187431085ff0c02237430489510ecb068c9b586cc8aa719d433985772d6d14b652f8a590e72340c52e934d227229bc70a8ddb07d2068c5fc82f70eca250a1f4ca5f14b239cc52e934d10aa44e4712936b0b5a068c6f64271808602cc856818d072a49444ea8d670c7e287452f8a570c8a190452c84c91ace16c41388a5b073e0d9c4f7841b204e460c1f4878710050fa652c873911a229721b3c73905e230d442a85ad03b614b2138ca590e72340c1cb8d6710ee2ba452e82511bb627bc201930d0f6109461788a590e7239cc52e8855227238947da85ad03462aea0c6ca1d14b202cc021839524a21dfc0c68a57154e27546b382511462297c52d8e170e4a340c3e78c150fa22fe2128c0b3072a494442d82511dde430420d86bd0d760ec49f1834d03e259e2128c043072a02cc92890ad0efe063452b8aa7072e27546b385b104a228c452f8c1f13de385c62f857f0e4a340c05482f107d232e43108433086a09c45f588dd062e207c2a988ff1c5e038c3064251a4a2359c2d88a3114be27bc70b872506ce10dc8e0418d816642b41ca92510efe0e5c4ea8d670c7e297c1e686450c8228c452c8d030efa0e7c52d8c150f8645dc9c587d1204e247c47489ef04a20bc461a88550b5a38bc55e818c8efb297c518857f14b218fc3bf885b0f6227bc3be83dd0f32227a3becfff0ef91ec681387998f862ec23bec85b14b2340c1cb8d6705e22b9c52c8a5d269a09f42428a690b5a250a1e6c04314ad0e565318043072a33140598395079a374a33fc52104590f3631f89d5143a281c30983e51df50e56531877d0166010c856816324de06e452b8395079a1e6443843cd854221e41cb89d5143a297452c94fd219e46ec3ee8a5b157223a486086bb0d7a010433f88531c5e3eb40d183cd08660c5233fcf610cfe37623bec0430efa2d443d7cb4d0f4b03c41d84799ab4e22ea3bec63f0c2603c45a647658c4219d23b1cef1165d1c2e30e95a88d8729c439f8a348d1323a40d18e2e8cff1424461459f937203861c180e08b3b1afc28b878c8abf146430b84ffa54203dc6a04395808649bc0dc887904af28745cc89ee84831d5c08cc1eb0e3503fe2fb85791c9e1722062c0f11c9e4742061d5c100874394793804281570e0c12040438166010c05580c30bd21734062808311e602ac2f485cd008602cc061805b27d21672062c5cd00b6157a061c5e90b92124424d85cd1e1621d42cf91ed010620b408c839525fa03fc12b8289050e163432886110d2211bc06280c309fe570c3b2459f8b92126c2cf8579072902ae33f8a63015611849f4467f808602ac6ba846114c650cc9cc83dd14ba296c3528d4c851f03c45a140ab815617ac2e4847723da4d3208ccf31218103fe43a926b23c902ae055828f02321dfc43888f300560404014867f00b617442e6920b0d1a003408e80ff0072047c13294e10f8636c45168a971482064c40c881b0af6415a33fc28f0abf02cc2af459d93ca28b49f593888abf38c44ea9213143a3874503411990e2167477881190abd167659786110cfe1732147c28f10e915ae20c8148851f02ac0218eef016621c43d38acd0f4a0a3c2bc80e90ba2482c23b8ef108d248c42b58c8f0efa0984344867f280d15aea708ba3075d0bae3be8261280d0a3e3bf8eef13aa381468583b105d659043c083dd10b2267452f833d06da1d8c1478a2d148215ac542428f9662296a055c28f10ea10a402180b3015600b42a185d10af2)) (q (ReplayFast.packedGroup 6 0x2f5a1efca4d0d3e29221ded5850c25098e07b86550c25008e793802284a327ac39f89f483b7116c0ed402394c6008c2308a1d184628741318023079a297c1288a5d0f8e0ef410287c70b4a0cac867908710f6192c47489191aea296c352872d1652062c37b43bd90de2dd2128c02304c635d4128956a8773164c24e83de84c7098c27543679fd2296a131c461004501a62ef8068846b04cc9ad4153887a44cc21d40238046298a061c6b910be1d640f890e88047054c6d88a59143a4a343e181530186008c02186b914be290c11a837106b626e48cf89ee846b281c1f287d50fa61f0c334826324ca0ef408585df009608d44f782c9233e26e2131ca0707ca0ee4816919f1939054e50e8a5904c60f340a98a5f0186008c26489d524561ce443d887d210e2dac1f783eb06ce296c1cf92370fc2314485e43679a061ce437783670b4a4a1455c88cd11d2257425a842b10a23a84735905f00ca2b7c36386230b8510ae2d2885504e2120423386cd0bfa37521efc5190a89062e0c581e084c7054c061804310fa0f741f584f313dd054e52f80c30046054c1e68a590f9a296c39c87d50fa61f343e186b906ce16948679265006e246c4ea922b1ec2098c4dc81a920be3a848da88c284c708148cf81e322ba27ba0a9ca5914be0f340618153004613243348875159a04043ea87d3219e239439c85a507be122431186d115d6170a0a9c87511e61e9c07882632792350c328803e8187030c021815327d22a4c5428a6d1ece09f20a9c0c3004613243348043060a10ac5168a9314a62a5c5428a6d142e1ce434f913904fa0bfc9ab8c010902302c48689670c3a16043e481528c3b208465282c7035910ae06193e8855b2dac0a040c381860e5c5318a5d14be296473989d50e720ab2061c42b14c6010ca198a1d14be030c52e40bd864e0c841c480bc818729645cf80c313dd14b61d792cd1e9a43eca01442b94c610ac73a8a27144614b42f1c3dd19cd14b673a887c8857008c52f842b22390f7e4b383de88571d6482693a288432e7c4f643678d7210ac21086550ca22df419c803f031f03c49e4402394c62874011846106ce297c0c78022896303c4017418f8efe0fac1f683e507de010c0c783cd140e010c2588a3089e73d3426cceb711e512c604584b114b1108640087ff059a1082258c669090e12c443d863f0856040c3e78a5a8997381401f44b18b4a0f8443d93ad0c96415c40d43cd8086290a166c655007d063e04587c30f9a1f4c43c9265120224bc52189ef031e281c1ee82cd146216946798b8309621e342818f190c1a0f340718b6489631db456683b101b603b4963860c86cf008c230836710f910ae35c842116fa098a210c8010ffe00fc07b8923094d0ef63348fea821716941f083bd153a10ec313810b0b7d0f862d2848912090f7e2c0905710410f3653e876d148a44b483a43678046297c3bf804314860d9c3e68eef14b50e5696692cb028610aa1b3c0430cd20e541dc836714b10ee64f7835b15e10d9e04587d50fa60d9a1caca590f9a1f0c1ca90cf023e296c35c8b7d04c60ce432880f1007e09841da439581161f543e9866906cf49945188aa3090e23947f585a517064eb482b8adf16f610e439d897c86732b3492a42cd96fa098c32a8651007e098420b83ae84c7184428c8521005e47a40788d0a840f098c68d402394ba008c53140698b4a192c6fb862700d1008e0118a5f143a081c6b442ad95a206ac0d1814081871a7c568819d06423b84341402394c6008c52f80b38e8a28c2011c043018602cc4ea8a4314be064c50e8a3114ba2e0c01140b394ba02cc52f828f9ad209461ee824d846221d2011cc2d1ad204cc3e3802284631e945a140c38166010c11880c314c508c63918bb304aa2c5c5e681c30cba58ec7bc40c38166030ca198043143a290cab5942b07ba04cc1f683b10252305c2d2864b067e28c452e8a5b14be26e455c8b83111230647ba8adf0c4e132a094c28f10e9030e0598d75182d02ce1cb80430252030c7b98a5903ce0674190832710ea4bfc059837d0179079e3bf86ca82533d74b3e8a591ce604a2011d0870046222457041298efe1b2c0d581a30252050451d8be3149905066168d690f8e1534099824c8253079c52740df93d627e461b89ec8187010c05980c310be4bfc43a8f4d017a0c8c1938bc906f60ce470040c387c6430205ecc072b2a3de2059ce7300861dfc03686c9182e015a036ca2314fe2a1454090ed13e9012603683670842476c2c78bc08087287405980c313aa012415680df093e018463680430f3e1acc7438cab1dee06743c787c317da283c509964d1361010e02480b3008642b40618d6713aa0ab406f8c6d14be295c22c8061093e1b1450382f307722fb418b805b0ba617b470d8e2502521f143968add0d4a2ca4444901b0b5a02f2094c9c10e8e050206fc2ad0166030c4ea8043215a012416683cd04620e54768808f1ace058c50383b917da037c094819d1d2a3a1c3b48477040a28c46b3857f09b2134c52d84b104a24c3a1cac049059a1e7c06186b30ffa1e3c073885b273a3c643a98faf1a8e017a118c2cd0462030a166c043072a295c1668ed11462296c1d2d23f18290b36061804918da297a156c04908c221d402480c324a20b3422c80611d7217b415689ef1372297452d937714bd) (ReplayFast.packedGroup 6 0x6362d2850882af2a845238a1b13da29246878a4b149e0e940cc81570aa503e6856808f13aa359c43b86ef01f216945238a1b13da29246a88a4f031a05643108fff232a19d20c6c5ab0b5a214c3b6818d0aee14cc2be8e5d0ce619142964533874a2fac56f88c107cf0f9c534418d874a16ac2d2884f0bf618042ff90150c12237465c81a312a2063479e40f993aa359c52190ad01f114b6695913e8a133d84283885505e227cc4fd861b1a06484207cc0f914b22874283c85107c23eb47b086a109bf2b5c7d28318875b39cc021802310ee29b400880f913a90e960d583cb18b90e863208abe858f0e4c8104249949626dc9bd8c9f2311004600881db8046010c8728a9e817b39cc42a4011817a118450e80430046359c1d0824910ee29b41e6850514b602f430d85bf00b652c42de801110ba43947068a5d140e26e459487350602076c52f88a1075a137c3d493150c7e0b9c4048e2315fa14ec01f41db94ba008c6b38c61074a15dc0ed4011804621748728043083600447b4902b0d0606448e3920c84930e8401180bd21ca1b146b38877008629b428383cd067e092452b8a07143a186c2de8a5f14ba26e44378dff194a15dc16385330c4e38948ff42498f520922283c02321ca010c20d801123ba3da481581910d050e8605e8461074111c66808b28874314141d083cd017a008c6b38c6d154a308402d8327033a070c52d8471151e27e44e1872d03b2083c1648a2688e3297c9c591e2874302f4a858022817b29641e68023017a023c6b385a5074216fc02d8327033a11c4550839f0d9514163818a5688e32ba401143a1879a008c3818d211acd0dc680b8f8e8493307401140bd8e0602f423880430046042c1248a58858f186c2bb830107420bfc28285091bde231c3a286268493359c43b8a430b4a09245138a8f14ea284439c861b1c1a47d46108577058e016c193819d0f0e45244e1913f06e21aba124ca43143a359c2d2869f10aa0c14195852d23ea0c04305861b1c1a0e84284850711862ae412487730f96297a305cd670b4a47d4182869f17c60f8453b8bfd058e12043e4861c8a5b284c5058739227229bc6108627030a011c47544718046010c20d80111e9902f605e810ba4a2008a05eca5900861c0c0118d67060a1c2c39c83cd0b4a02f41cb91f508e2186c2bb852d144e27e49e88c411c1a0be40858fb5157114b639c85a50c3616f4240857704fa0be418089e901b7231c31340bd8086008c6b38703060a1c2c39c83cd07c2169405e8a2714ea27e49e88a111842383430d805b0b7a15dc19384811f02036c305850d12ca258c466852d1f6902f602180231ace1c0c182870b0e720f342d2913917fa02f423889e714de19dc50086279bb6383447440bd8e06010c0118d67060a1c2c1e685a517fa120489c819d0d3e0f84193805b184216fc4f98627202e4bfc43a906d017a26f2385ca771452293c54789fb0b4a186c34f8c21186631c480b885507c216f4296848112d6232480888f72bf90b1e39c881b1ace0f842d2830521d60b1c38589c30f0e0674969940d0c4e2bda3c3c73915a239f47b98b0b14751c2e89c827d17fa06b418084811911187639c91f50d3e44e4853890d12ce160430e4703a1ca008a344cae50b4a16f42408f611bce01ba33dc61b08bb190c2d2907b236613cc2de860519623d1c22e8ea28c5b0fac937459fa36e1fdc83e45598ab21f9a2c1c69d0e4e458c5b58fe710a914b6429900b2535008e34495a7004513ce3168c5688e71694302806f0a1209c4481443b920201be2d2806e884329342ec8a7486cb286ca4b84208047008c92e868881c303847c4869f16d638dc42a82f71f1e1704186935081c71a7c23940238046298a037c5bf01c63cca011c02300de1c0a12bce1914e901be50e8a5900461c2c1e68257004629742ec908d171e1a24021887f10f632c489883dd0f861f747f188df157223f41b2806f13aa03843a0859e80df0cac4ea806f13390d962968a0680df3c846264023804606cc03743519d32215214bcbf513e9038660084f280df1c2c3248647143a297452c8e7300de296c3eb8727173e1bd45a58b2716d231ec7aa8037161e247c48d829712c20622037c043148629640118a1d0d1201bc0708c7b256221f2070ca1d215a27540b186490c8e205c3e187df10f23f8c46f8ab9124e23f421d873f0e820d944dc8153133a19b4572809506a203844f7406f8086290c52c8023143a1a240378a0718f628743e1858306e6105492287871339160e3248fe3124e191c3ef8ab9143a0f940b1881708761cfc3a08a311372054c0ad899d00960e244f781f1067501be52c80230b0601bc43e83dd0f5d160e3448415248a1d5c826406f8c8e19243ef8fe3124e23c455c8879060a010c5218023143a058c344881708761c8c3a089b902a605640ad866d00de41344f7406fa02e01bc6f2443b92ce30045608e4517d619ec5fc85830876121c839478787c6412219ccb7d0f4a0ce23bec72919b61a74196c6490c8e21f42aa832d053a0bcc5ca4765ab9e46023a3cec518fd19ee5fc8e450cf51cee3918b6f11591c2e0118a568def2ff47e496608d9b277c68989d88d8f0ab453a4689804657022efc4ed07c213ce7c48bea89db16943138fba89d713b450844b5890e398a244c5150a89119e867842b9f56)))) (q (q (q (ReplayFast.packedGroup 6 0x186c321907b08ba01bc43d890124c90fa60908a7113e6267c4ec8afb05e23e9c62543e194fe28ec84f900e80a7281c91e87cd14b6014c00343cd940e48f49958c78825729dc4f9812b14150f2e1e5800681f329c451a8afb201d02ee0248163017603e41d6c04907420e964f7810b874a281a07cc0f9017601240858121195e0eb44f78a07074a04aa175cda3278d042e00383850d82014c9ac40f9817601241a040bb800e02ec1c28b05287a458496083232bc63e047b794691b7a014c00594331682184205dc0f905d602ec43a810b14bd02ee02484c90b6206e493789d51d3a21e405d83e885d7001c17583cb89de485447942eb809203e493783dd19e621d4479878126b233cc47983af0762154411680ec81f30bac07c43ad93f629dc50983a587ea03aa175c0490bee028c1758341837249bc43c82b285d717243b185cc814701242fb8007156a1ae41a081b924de197c3e183dd16fa21d464785c90b9a23cc64a908507663bc408d85a308d2028c0a482ea8683001c277847e81f303e402485f710ea17242b985cc81f30d043bf804901f2059406683a101d6190c74781db1c150e868e18a0a81f3001c1c2943d22c24b047c08f6f268651a46de887500a6002ca1980f90e5d0d060038385009227ec53b80eb07ba0fd45099161075e0ec40c882a519dd0c5652785dd14790c3676c89b8861750cc5558a4d14964dec4e98c4f05e6192c32688550c062b747898779049642f2160ca13139a28445078a050e5a1a9462785a510aa192c32682f515ba314cab542bd9ae6001a151c8e91572231c56f862315c9094e1c5825285270a746334065890e2d945bd80651f2909c6003843110c6019482f831704f60f6a10eca4d1ef635a20e6c85f03e24b7c8808bc51b564b640e68fde83b730b4b30863f1f2d06662d28a4282573c4c76141239e321842085ca5d01f330b46b4863f07ba1844ab395e081cf297c04aca07012a297206dca5f14ba281c53180959c9227ba024cfb1000d010e5258b291499001e0ed8006804701bc5728de6800f042c00340118e6628ba003ca1d0022008c4ea85050092359c1e685a50c3616f423b800700861e7c3598e870dca06745f68a07083604aa021c0230022275491585051ace0f342d2861b0b7a30840328e0d0eca036c02180490d8a522c2bb81230086296a003c0110046275491585051ace0f342d2861b0b7a11dc61080651c1a1d9406d804300921b1443b80e70eda1e7c3598e87251e067418a83cb01f215dc003861b0aee30840328e3913ee14b404a81579cba2b7a07cc0230022275406d922b0a0a01246b383cd0b4a186c2de84770d8a010c0738e87033a0c541e58bed0f3e1acc947876d18420194706876510ee27ec5448a13265e0af407c8cf51d26151c948803e81f3156427986750ce6153c5fc40e78b4a186c2de8c2100ca38343b280e70aee03e4091c72d000f001c42a40f9950e03e44fb40e793f603e454740db8022008c4ea922b0a0a010c6b3887710a2214c17882f305ea0f343b28c210c36383418585bd08ee039c09181570aee0664160901908720a8406d4157804601240088a13151e106c3cf86b31d0e1b94095c21d22e5048e706861b13f627dc2bb81990e5a57aa073c023002227542828d672456010c1e68c210616383430d876505ea0bcc178885110ee11cc3208a5f03321f2c80c80db8e02296a021c049004631b450e81230086008c1958d670022275491583cd09da169402488770a0a308471c861b1c1a019452f8a5d133a15dc2da886f1372039c42a8e250d5a036a073c2c905e60bd4900830d0332406410740438092004401180430f3e1ff4095829301ce2e749f641238086008c6b3801113aa48ac38183cd0b4a055c510938513d228a471c8ae50b7a0bc42bb84770256289c6388e251186025432281230ce9025647c8ab9012a461a0abc0231ace00444ea922b079a169402486c50a0a308430d8e0d00ca16f423b812b02ae27ec4fc857704e2389442a86ad11862ae416087cb238220742be8dee84e3008c6b3801113aa48ac30d85771c1a13b443b82f305ea4804239819905821f2c21f8671103906667428403222d055e610806501f22972095c0490d620044011879f0ffa0a8c74340f985e2383430d8e390b4a389463888c3118e23e448180951ff63d441d0806e80931c0c0218a9f00221c0c01189d51ace010c02483cd09da03e49c28a23144a1c9cafb40f981f22962003c6a70d52230c003917712aa3974b09848c81f30f343818011215a012407c802313aa359c09580230022359c2d2808f195a40e47188854825713b42d28aa102ae186c6108e0d15ca16f45698bed05de04ac7d681988257169430d85bd09020f8427682710d12240c4b1864102550bbe27680e082af16941778a76809329641e68043004603e40088703215a27546b381571142023c3f98341207a012469684ed01c2289c69684eb01c218f20abca65215a27540ab8a1d0ffa1ae439d89d51ace42b452f82ef9a06066627685071ec249620abca651ace297c39c81570c3630842de82ef031b44e452e415789da038453a40f980221c0c0118043075a2a7c04790ad13aa359c07c81570b4a06345118a712cb627d45408a7d0c3638342bb932f15ca23a461a903510a906360ab84ed154206349c295f71449) (ReplayFast.packedGroup 6 0x1bda0a0d5cb14224aac15689cc80df4d2439c8a75133e2764523814106da01ba05dc04900ca012c00380bb1daa062c12e8405126a33cc69d83af042a09842a8827105561d1a138c0f701e2384c01f8acd005e1afc3c6856d1d3509761868e53282226c44ca89cd20ba312a10ac0492692001c49a825d0c86085212ec0f111e5085600384050d720cac218887b10fe32c43e18c0325320ce20c5c99f13b2291c4de806b01f3417486140bb800e0124025806506fe03e4138821509920974102832b1f6e02ecae58f131a4e23a448c82b303160db417989a30d3a15520c5c9dd130615540c58cda8567266c1b689d2817701240258065000e0dfc07c93491f6e09c410a84c904ba081419582ef0c920d0478988e9123202ec15982f30b060d444d142b39d5227744c182b3246d0d461798e6d00d62f6c1e08e88817702ec525434188e62812177d3490e723edc12e887b10fe313c7548ec5140e3b344d182f300d62dac74c8bdf0b822d4c42a421586fe03e412e82150c92281c4ea8a5b148626747188f1306da160a10ac25d10f6313c7548ec51346085451c427187960aac521425d86fe030c4ea8a311486267410ac06b201d03e610287390656267c4ec8a4706da2dac07c80c314e6391c34e8b31246e313c3f0829d026642f2032c06514b1079e729913881fb0e6c6b44065a4860194024936900a603ac1ee806500960444503899d1e26349c39c928b10f627547478a5b16aa03f46e141ab8922148459785d082974a2c63f4111a202001a085c649172902ee78987390d3a2cc466d87e107f2446485e40658092012c00389350af2019467487390216012c0038405075e091405d943304b902ee02485b10176001c49a90c10d361af435d8e131f3e1b32085c007080a0dfc834844d2866028e15d881a80cb001c49a840519e63bbc47985d1156a1244076404b94be29640258049000e01941468f9900960854032406f9cda0382032c04900de048439c8a57014601944f389cb13da39b47898d271f6e2dac74283c10356329a032c0a30092012c054806f024232bc39c8a5710c6042c76a8e53282226c44e686f120ee38a482f8de123022154032836a821701240378121195e295c051810b040a1ce47db91051fb6239455c88e91276240448c821d139a1bc41388a048217190c59c8c6902163dea051c04900de0e9452b406f94be01bc52c40898afe3a3a037c06f009602a402480070296022414683871eb630c42eb8323033a016c89c8a3b149a0d046144089872e048404481111486079c1a880a283cf176409087390d9a042c17789f8822304841cb85b10176079c0ed89f913be3edc08841e782421b349428fbf022227e20a5c06f00960124003838b02960a347ad8c310bae0c8c0ce8a4300b644e451d81e70683213c5b2414b8e7201bc1cb804b009204840a083410296290c1f489f9055a272a1f4c049072e05041a0814b14860d462ec87391f6e441469488e5119a2ae449d896504e21bdc4ef414b800e0e2c075887503b60f740a58429257a28ec2f69567191d0d0693b81418e7229d474e89d91f122c3c89c8183028101be52c804b00de0854090406f809608544f78049009601bc1a0835111e6364c003427185e22dac74c918110aa09c47504351872e02a4942810b220a34a41a889b70222274a1a8c6432c06001c054843110ea2b343d38101268a05743928a3086831ce41cb80a913e626f410a89d902221f4c9704215a42e001a088d1050e72001c218886305e2435c0d490c311ca41dc088893b07b609e401282151042395c268961080df27bc1e583970096014c085806f1485042e2ec8643068101be003838b01d6052c43a8acd016e28c2029c04914ad012e52f8a5913de014c6dd804900de042c52b8a07247a45ec70182f907ea349c0259265148602444dc8ea103a20d421a0c61b1a5210ec931410b809201bc0858a5680df297c52c806f03662972155c5a50c363f3a0d9cd690f8e178a05dc9bd138630b43e3966117fa3edc32190310555028e4fc94ff139501be037804903660f2a037c3cb00a60124051876d072e580c43f83dd025601bc05d8a4e8257001c1d88d3b2b2a4d0a05dc06f07d229244f689d3136e266ca1c926300ba3a847cf40a394be01240038b0500a622b42d881630146132452b89ef24c626e44a789d514b206a472b8e1519b9014e52f80bb00a604aa159c18b0aa9087671e917b1c060be41fa90708177001c0958385009202ec81083232b2a0ec41ee926f079504ae02480bb02560acc0b283a10c92191c10e80950871087610e8a4e856704ac05d8049269204841cb8a4305660d0432486470872275452e8a5908860ab221cc121150227ec54789e1134e1a7c178806b10aa0d548338fe6855b3e2415643418242054454089fb151e27844d382f1110201ac5ed8fd31896176c43d827b0fba3a220a8c121000e10c44318c2d13f226944ef82f111022f6c62585db04f618c40a842b394e229dc53a89d90e723e24363412b817601240908205087232bc1a0812b14be281c789923d1a4e3edc3e688e912320acc4ea8a59088627bc43c8a4310e62dac0f14473800e10c45068a13139a283c3e6877c887f148425343e9a692291c2d283e888731db405d8049072e290c03783ca88073f7c30980f7007d01be9a485a507d2)) (q (ReplayFast.packedGroup 6 0x1172046c04b24ee04aa032ca5f0096039c02180a90002001c218818b0c86019463f406988c211646ba825480cb1f543e9966d0e4a317c43f8125021e0572021ca5f00ca0004024800701fe010c93390b9250e0de4aca81bd00d235d430b86130aca091c8e392d9060501a6032800701fe010c85c9595126a000402d9267009211840348c7f18425962034d34914ea267c74e8a47137a4bec50585a50b7e21ec3118eb100d235a2021c04900ca00040218ed5011a281c04bc007025224d2046c04900863b54025808d298a344c505408d81fe012c03280bb048a023463f82ab2cb1023602480ff009629d474e81ab185a17f43ba40438096012407f8065065600040038431040a4b1405080a3099241e4046814100862aa44e989df13ba27343528c4f0aaa192432382ff16963c4c85e4043812e0bcc021818d06da2f6cab583c107860e6c1fc83f718963edc74281870aaa1dcc543418d934a03a44d1404385e629345258aab2ad6010c62783f907ee191c46f8b4b0b5e42f204bca11140a283c39686a5012e2d2a0a0ca7517ba29cc50586a5189e2cc41fc83f71fc1028e050800100ca012c962804901fe001c00f814104aa0634051956b1e2a05f6747857f1c1605f44e88a0314720bcc074c6a50aa9028600080650096081402480ff0656001c0f39079011a0b0418585a524c24d02046c75f000e0dfc2028935017633a45c3936319f6099c04681e901d2028483241e7a58a0cac218801f0282095463f8a7513b2291c5398c2d1ad216943528f47169619346f4935a8357267c4ec8fb9148d063653a8a3514e62cc443d813328161f64993418b80c249820c4d2c510f505061bf86b10ea62fcc383412b8096039e0248e9d0371019652f8001009203fc032804b24f2039c0038871204211141264065809203fc9a481410002001c21888631daa012c03280530256192432389ef1cf62754503899d1372290c43782f107ba0fec43c806b1aba0d4c7588dad04622ae40ce86311d323a0a0bdc24913d90196025804901fe4d240a086cd00ca291c27693491b7627cc53a899f1d3a26f452392fb05e23f4c882806b1d624a147128dad054503fe00091990002012c07f84a513a903fe02580490bee49e407f85cc8283000415e820500021b1402480070862218c0b1804b02f6295c0a086430c92191c4f789d514ba26745218e7b07f639243e3806b1aba0d4c47288cd04f624344b28631035e1714356818308ca1de20bdc04b0092000422c85f7075a000422c804910ea1ed45a18c8f018a4dd49374151947227ac71e8a028297111461e41419b3a04ae0a88a42822311bc37440658c8631fc6ce81512cb1012e230800194be2964025800700024a1c032819d03190196000811100ca2962088c4d9009502de05b80e5a5b20802032c04b000e00041bc92872172012403280e500a64e641ee814b24e656540889147068a02840a28612822343ec2718ac91fda46341a240e586f202dc96c813723fa4ae205bc6b921f638cc0bd84e280cb02dc1cb80070096000485c8379250e06d4032805302960444aca86130c7e0392088c007156a06ac6b540b78096001c0009287016e43ec50380bb9c0e001a05bc007250e067485c81b500ca02dc8a48a0e816f001c2028b050255019696692cb081e3022000ca5900a60194025832b0092001c0008ed5040a01bca198f731e26349c7db88e914b6246452e818919b501be73d83dd2201000603280010096001c0378111080a02ec1d79433016d04460f394c48177217c0038381126a29545c492a5248e33040b781f71cf21aec00584bf0a3611d423b934a80df001c025806f140e0194a19804b000e10141d780b7848a2c3c52e406fa0d2281a032ca590002012c024800700a601bc0328ed5016e02ec52d839f13aa0bcc394855481cb313c52d40bb93a63edc7898d2711d2256c39c8ec51496343c43d894b182a118c6f440b7840a1ce41c080a90186058c7898d271f6e2394467801514862e0451840978f9a0cb443d406f8092012c0008053000e03ac1ee80651daa044455a80b711e5019602480530096281c195800708620e5c202893501760ebc0b18c7f0c86197c13085510f861f543e987cd10fe2e5408f902d007e1c9433c8a310ae2296c25e856e8003012c1958049000e10c4032934900de29c44d089db149201ac6108001141a02ecb358a7f185a35a47db8649172a3c4414e8097115a26fc72e881f1d6236b4633866b15ca2f7c60285a71bdd025e00380a320d22a82000c36d00d603947898d2716aa0bcc7db8ab911ca23a45ed8c4b121e233c47d83c1035e2b8472280010b8a025c2418fc08177001c202893519e634ec1d782610aa209c2037c04900ca012c00380bb00de3b5412e840514860ebc12281411d4e2c3c4ef41418e720c34156909f1386430c0d4885115a101be0248065017601bc39c804b000e0504a19926101463edcab5818b2b963b3449782150dee0db44d2418b809201949a487390176001c025806f028250cc051942b2ad63edc1a08ecd031624bc10a40a3800e0dfc202893519d2028c2264141840a4d2439c832b08621bbc8348fb702823c4c6938ab911ca24bc10a818b05660db44d285df0ded062e39c8d271f6e3c4c55c892f031639b41a880e1134908564ef86cd0ded062e526965918fe) (ReplayFast.packedGroup 6 0x29a40f14025822a0834428869f0d463f6c04b8901123e24f4498863b004a093c1ec83f5020e380a126c3f51fb610aa0f3c5e70026079a124c86510ce04549428f1f19ca18a41248fc517d6421c86788e484931ce413d82c50da220849b684d11dd908c612291e4842b17fc3bb409b81360632106c1150d96405414d42018eaa17a489193ab003a2c344148f3f19c5079e56f88dd121223d486e807283c316643aa8842834b0bc47ed817da20a025e55c926525c1003e000800f012e05f40d28a4714a252fc6b3861f075106ae8039360834b003c0be81a502562b2a0d2c001001e025c0be80cb14f105f65218097034a00040be41a58002025c0d580e9034a42b40908e0920d255e20d2c09703562a7c0d241ab80024ebc4f14097812e290a0a8d0c30a1a0114326860c82932d6c56f87e116c6315448b86a91eea078204bc0ff0292003c5658a59012e2754007815102423824834877f01d23abcaec830e82a3025c4ea8001001e1dfc045815114c1025e4ea81ab012e29620d5c0010242382442f906909fa07c435e86bb05a60d2a04bc001035627540078a6122ea297c39c8865012e18942dc89b91d5e1b44364934d0eb20e2c503819d0d3646440618d53155e0b7c94141ab93aa069600780e902a21ce452f418d86fe063204dc37f01350636075801f03e21fb42078e7082fb4cec54141519eca0544428817c831718bc1838ff0813713f435d809a801f003c0c4d34701d105f642786a302f9061e3f5927a82fb1a846ef84de82bb009c5f5896d1182161423d84af09a5003e0078a42829303a4095d0d51acd039e0788d3d09fd003e52c800f13aa039c04580e914b61a74426812b1ec2438451840e793aa039c0ae800f029203a20aed22b1c12563c5d7888f111a2d3a0a8cb6b025505262f78599012e2b1450e89b9116605d45d2869709cd039e4ea800f22ea03a441f92131eca442c5b5812b109e1a746ef886501ce268a095cf6522162ffc93a8bea81c33b0443f40639d5e2832007ca430002003c4ea80e100c61fac0458a6114b2025c4dc8ba524b5025e3a081a916d63d948858fd920be2fac7c78f56801f296409580e913aa03840079569116644d47b28d2d012e2dac6ef89b9146206a43a1904715ad04ae07489d500c64354092956881c30384915406394b203a44ea800f00c604ac43383cf143a05061c58bf0825734b4b2f96732391018e007812b175e12f403195688257219c1e79123144e08344d940e182420384704410f8c2214848f440e781ce2faa007c00f021d04a68078a30824b22cc3f586b90eaa16646718da9078a0b740178173191643c4166410f93aa290c8ba80e90242219c1ea83d710ca18dc5f58a59133a039e03590671c6e17045a980e6801f003c07f410b91ba411c46340ff93aa03e6ab480e980022982070c8b305ca0dfc03787ec801f03846c483691b120c343f586b91166217c3aa8599142a369c6bb8a1f1096210c96c84bb039e07dc5d582bb1a7a003c04f816d0292195407480ff21aa292407c89b681ff000454189c701f31d040d4820e81d3000477289e281c300048ba80e9003e03acb1789d51a5a038452489b71e2e2932070cd2d061a219c1eb83e101c22962075c2e50eae2f3a074c0d913aa03a452489b707be3e7a074c0d901d229fc4e1909f01f103a606c8a590d3e3452073c85519520bd417b8f8e81b31d5445982e503e213f41bf8ba500de1c347e140bbaa223d6401f40a3a6920a342eb40a18e8226e204bc9b9035238a204ac647011b1f7443d40079ee63e0a000c00717a60002037c16d081e1152034c84b06ae13c2032d51108a5014e0ce9352809729749c595128003000489e800680870e1c0b7808101b1008e24c8a6a8003298c00080430046001c1c38c2f2c2d012652385a52ad9008e52f804b00460004024809726d20004025802300d2025c264805300ca001c83c84611486296c52e8e3101d101a6029804b0656008c0008049000e10c40378ed5012e2ecc50189b10afe37ec0348a11185a35a47db810a80df019402480530096008c000800708c24b1404b887b10fa01bc12a817c8097297c02480951daa281c003805300ca012404a8ed5009604840118043000210c4431887516860234080816f01e227e44ef89c3149a108408e82f100b60c5c18c8dad034a18c41ed8ae50b7e46e449f4095809602540118043000e0004050801b0ebe0e2c025812110e221d45a1816f01e22cac08e805b011a27e44ef8b3d033a090c11f844919fa4682050c0a10096019401180430002012400380a302ca18fc05d816504aa0544044956a81770e2c35887530c26184468293ed15c605bc2f892ad01a5028e003806514860e5c09080490bae0284102804b0046010c000843110c621d45a1808d020205bc07889f913be28ec705811d05e21d14818882100b60c5c3ea82791a1a18c424185c48143012c0118001009229d414783a0811b35a41ee823080d30f2c503406594be010c00080231d920124230806526d20004230804908b2023403492c514ae03ac43d808914610236011800108c201241d6806590ea03145a1402380020124032808d14ee293c32185a50c360284547802303123f3ca6340238c3616942ec864313c227ec63482f120f631c47128022814301240468a7700ca293c30d85d90eda))) (q (q (ReplayFast.packedGroup 6 0x132402e80411b4a1dac4cf8719171247740fd40bb97d61ce443b86ef0176416450081511366069402289e8834b07c48b88383272905460d48f9f1cae21447ca84772186017402d90d1132d02ee37c8a2681430544074803113aa028437c94fa8143003c01880e901421cfc05d918f1316219c3fc8932814319a405089d4817702ec0a8c0e90062297c6b3937d19ca239ca2040bb806202ec4568d2d0df2371a05dc66901d200c44ea800f014316c475787ad158a0284547905914510286047918f1421018e3f988a91d1900c60188a62808b0bc402293091035011647089851a56343467f87e88063296400789d500620544074804500c6028410285b1158a1ce44328eaf1eca219c1eb80bb034a3c0441188e115be280c50c892d20d20b444f588210cd6498a0d2cf650e722b14102944114424cb48348819104227cc3ea87d305a2435c66f40bb90ce0f5c7b28739158a1ae4102875914ae3c044708adf125a0b44410881b0cd61f0c9318b6f13dd02862d88a59040a2b1439c8865017618cc31a8eaf1eca3edc470802715be24b44b282d10dee2084513866b24c60bca031c04501d20544018881713aa069413880a10e46255c0318001001e19fc2f486b904c60b3c96b963716be431c9058bd904b60a1c1448b330a3e37f2050c271001e05443348045040a03a401889d50b623abc7b28a0d10ca2b144338a2307ae41a499689f52cb62064050882084e300040a881a50d7219a4022820501d200c440b89d5001e16c4562873910ca3d94433820d07ae4afc996852b0a6e206441086d10f861f543e982bb05a206745ec89270a42147c4728f95023e435c020803f1cb62b64499840d0a91069600785b113aa00c40a880e9008a19a452c80bb840a2b1439c88651d5e3d94433820d257e1eb44288535144e206441082f301431f543e982d11fb6337a022ca59008a275401880e9112a3d940a8800f0b622b14432827110ce4afc1eb88dd15be254405080bb0bc2208c818847924ca192438740a1801e16c426480a0808b03a40078151006227542d88669034a000435c86691eca205c85d8045141a098c96b82a5158a21944338a23257e14ac165404580021ae433488951eca205c85d8865008a219c95f852b0a6a3f6440c89b10f860af4165cbd90f82147ca889566834b22547b28817001e16c4433886507ae4afc996853710324724b3541518062275400785b105a603a40a88a59158a1ce443290db0c3e18ac5108f6528822b7c83481a513e5054644a928521b634bc7b282ad19ca0b2c3d68beb02a226f2165cce505950bbe7a9881e85a70bbc1028031102e0b4c3bf80e921b627547b28d2f1d5e2b1456f892905a2206c93290d7143a0bd6503906913dd0bce508906913f10bbe0748031102e0b4c3bf89d5001e29647b28d2f250a19a42d88865059618a43d68beb137205464af81a91f3e566c823884f10a23e540a888e485a7003c2d889d5006219a426480e914b20b2e39c8f651a5e4a1456288650c52238456f88dd125a25a44a8858119ba206441081a9059500c60188a62859f098c152caaf29c90a3e1318b0d051d0a6e1de8690851f1d5c42f9049229a321c35d8f19208500c601880fe830f1e3c1e28845054a0b9a022c865158a3d9443389b31fb24afa018ca59006201144ea80e914be026c7578f6510ce0f5c1478f0117d62b7c4f78d2906aa239446d8b5707ba281c52e81871a7a1ba4078829a851f295c1478a5e858314843ca428f81d2003c04d828f05821cfc51842c1851e0b943ab86690b6221947b288670f5a083495f88510a6e1b440ce83a3039e07bc4f78a5d06621fac1ee9156806300c452c40bbace23372018c0bb086201144ea86ef001e16c40b180e91eca2194433811501421cfc13892bf17d623844c0892d137206a478b8df92b3600c40098de284e33c047ec89bc814302844338865022a3d944dc81a91fb23bf466e40bb808a275405d8001001e011433489d50b6222b454a89c503523d9413842bda4f6418496b82b38caa100a05dc00f0b62080469680e910ca3d9475788b30cd20acc433820d257e1a6c29584851fb247244d887eb2cde00bc0b980f121e201d4a9d8935072202ea159cf65136a06a4138cfd91a723af4432404594b2298c07489d52ad203a44ea804502ee3d9413887230e7e297c697800f01360b9445988650c520a3c4c589eb15be2fac1aa90d71572151c325951110f6114c3e18fe302e6477c69e8a3a84e319a4757800f0b621eb452f875705ca22cc52e8a070d721facb378270808b011452c42ad99ca29c2022ca6313aa003c0748045115a1d0469681e504022b144d9420fa19e083a0f2cce51379011637785b11372219431586291eca23744a888e1125a246c5f58adf158a06a47cf81e52b36213c7ca90d7167a2ae4022864b1fb9083e7f19083234907960d4959b059e083c0f2800519721a8c6dc8f3c8227044c08a831c85570a8c4328867022a441439c8025104618cc69481e3012e09ec4a78cdc854721944338115220a1ce4942862905462b7c0f190cf012d0a8e4328629220a1ce413d827918562b4440d884f10a21a847ed809711d224bc75089190a1a38d4198833510f237ca14dc78307650a3e8488b61174909c66e4884b005e164412ec17300c9078e56f8fc5122e0be41fa917b1f56) (ReplayFast.packedGroup 6 0x3120a5d0d514a50316033814b05ea13bc27680c509d6275452e8067068e0a644f743478e9e1ac442f8405126a0ebc07b967b161a0d1c01f838d097e384a062c2f500ce052c27684ef19ca018407980c50f7113be17a943b2aa513b68db89791cbd0bd60a584ed14c6019c67284ef286a0e5c52e82f505322752277c7eb0f2e49ec2cf8e5e89db0b94033814b0d623cec0308b6d031a13b44f2882b1d5e285c6728061018913b6080806700c2339427680c5287627344e589df1a4e2b1c7678f01216913b63a786b10fd6352a082c4310656068c2d2810489d7196c43244cb8862132a273c8e51e050fa653d865b07d1052e0a58a5689bf18fc0fa414b8296290c5f280e889b3039ca77878f0f1a4a7c130851f1a3d07d607384a70a3e07d2257ca0713aa3abc07442578f2e1acc43d825710fd12a62549420869734c478084ae853334c41a5414b829603fa089c35122a61f0c43d887d0c860f74089414b94c6052c76a8a5700ce10c4503829909a7296c265c9b90d56297214cc29903490d2e7b28f0106962faa252c6430c3e4d5459c42998c861e5c3598b3910f6095e1ee87c3074d052e4ea80f9029627520efcecf1e022b7a0a5c0e900ce1294a1d84d310c2095c2508499171a298c0a584cb03be1ee212bc4a509a6019c5318ee907161d7471d886126e60f7457f90b721c620b42e841df81e2393a0a5c2e50eba0a64aed804103be384c1da93c90762571c0a5826683bf33945398e9f04ae221453a8a3513e6193435281de89a7298c03384a5287621843ae849f1c762f5426588590d6a384c3d9937510fd132e6728e9f037112be7b28bea894b019ca1d8405094a0dfe202837f0eba42dc14c90e31cf220b486c93c70dca03b42508b6c89531d7435987971c760a6487184a116da03b449a44a59f3a0ec211acb2718d608d46084491acde34da246c26301ce4614265447982ea3cdc0178887255a4b9a239c4051ba1118e2f4859921224eac89190a302e600742fc85691a7a3604231446f84c6461401f95111a0d118e45985e92146166484893ab224636440b98d41003a224ca9643318faa499453383fd06610e0e1c18da488c33f8c6aa88e4869734a4607400180020d2a22ec0010cad04f6000813c8173000405c445580022262224c0012c6d032e00080ca887700048fd44398002472a215c00116b900ce00080328853000427c436f80020dba210c0011c210fa60008dca87c3000438943db800220da1ecc00110250cde0008336875300041d441d5800207521ebc0010b950f56000911a879f0004b0e43cb80024bd21e2c00129710f0e00093048783000499a43bd8002530a1d9c00127210eb600084a8874b00047c24383800235ba1b5c0010f790da600088b686a7000445a4351800222e21a0c00113f90ce60008a2a865b00044f1431d800226a218cc00114a10c5e0008a94861f0004545430d800229e2185c00115310c260008a3e860f00043df42ff80021f0217bc00115050bce00087b685a700044e342cf9a0e100a0d5c8dd1e220a744ad81aa854b00041568a82851321ec88a8864834b039c08981539282185a033c06714b1044e07383b080cf000401880670226359c8b48001034a054c0338a790062032a0a9c72700ce069408989d5001e16c40d4815314ed06a66728d66834b000400785b100ce044c6b389d50e4e023c5308ce50f5a29d2089c0670062044c00080cb2b45044e0188a5b00020694033811313ca2cb4516411380021c9c34e811313c627644e7831b2262407c2c3411380022984393869d102e0c6c089858714ae44c450e41139a620f5c5108869006e06a408941a581d20a244ea8a630e4e3abc34e831b00ce4e3c52b8d310b0e192469481a4850f1e6c2af41a598d621fc21881631806187c52e89ef140e068e073893482bb147c253407988362174a3e8fee80cf03a4033800f0062275452d86690b62297c393815280cf03fc03c803113aa03a40d287f9011e205c52d869d1ace19a452e8a3100ce05044ce4079806201e456541538d3a3d944328fa30e3e219c80a81a3022a3b8c95f407981d20a1c00780790512298c3938817040a19a42d8815d006e273c75787ad1402289c13180e70c2618fc328887f204a00fa01bc727226e3f5c34e831b006e40b41f7886b118a054a01bc7270d3a1f8489b8587006e0f4c4968be710d10576393869d226e3f5c18d8151143901e65318289054a0a1c17288b301d201e44ea8eaf02ba281a03cc7270d3a0c6c3f082cb13aa34bc844811f0c9a435c6a0887f07ba0b944598a0713de0dfc03c8d5708a90b2e15d82bd8792414a15dcecf0e4e1a743f08fd7211237dc828415d84c6039c6a086130d0e194490740678e4e2c840d189731f1230342f3806705ee0c24829815c80cf2ca40338ee2854b03a4334800f0b620a2439389d50f5a2972144c03114b50a1e4ea8031034909c64598d41108621142c88f3e834b26e46288a5a82a3439c82a8bea8177088c01740a197d62b5448e88ec808b216c3f9918f0eae1f6c37c8b3f112e226c75686591966136c8a5403194b200c44ea8d6710ee1bbc00785b10142205c39c80e9158a436c7578f6519ca34bc3d688dd17d6254405d8a21288229d467b840b0d721ff46798151040a41a402289f282a3216c4de81a91f3e395c66e8f9508ee)) (q (ReplayFast.packedGroup 6 0x4cfa06bd39910f6297c518808914ad02760b181b9094a391a04dc6b3080a0ebc12d809b0f42128428c8dc50a89026e258893480cb1d7c0f6934680030194856800100ca04846eb90790135000603290ad0002019409088a913aa382417290988003275404e80651c1248ac0a088b305ca04841a78001080a113a04ec9d500ca0db44ce818f00ca38248568121033e041404e811109de10145218a5701d2058c52d862f21aa0ebc4348245062216fc2e28a5d146253f442785a709060d2c3bc91631a9d0276032834f024242b4704818f020a067c2f884ef0f2e1acc3ae82e5080a35246a0809d02d239c406b821b0dcd04461858a8d14f6294c53681111525041607480651c12048443690ad111e07a40c78971020a099c703943a8223062c59441059c121d740cf81050616294c1548110820b1e5c3598e090eba0b948c8801b111e25c40cf816305b60c34187831903460e5c0e3861b0209068e18c876d03d2205c748867b03450b6e704819f1c121d74a1d8a43055343540e3c4cb1c75068e3c995af005e148473c81c6833f0dfc277418f80ca38241b690ad0242003c0cf818f1339067e531884d01d2067c52c8f73187d067e757816308620cac50381a3094a295a0c7c76103d9051e77f8d270b0d019607489d500ca55a2062c61f148d0196074814700ca1be4062806513aa063c52d8d67033243240478a5c831f051c062806513aa023c6b380671e16063c52e82a914b63d142788a3113de26744dc87d905e2579c0ec8b2906ba004c7128c850b5a3b040cf8aba8553051c03380650bd648cc79b8b13228a05d445491cd08a5063e0a3806700ca2754a1d875d081632d46668d5f0cfa34420c6c39d1acd051e074806501ff05dc6b340c581d201944ea808f027a50ea032c0ff14c6051c0328257031a01940a3818f018a019c0a084ed01d243544e98a4d13da3d9469782f50531095e0cc80e913aa26746228a4281332c3404c422390be1d3c3588b0d0132287c1c685f5007e12fc2b492b70d1d051e0a380fe831b019c6ba818e828f063c03380c5116606340b682231aea051c666840921dd051e03380c5031e06341118d7504ae0e4407481470f8651ac9f2414782da00e401d88b31e761d3c05d82a908ae114441d814719150aa6030874f21c639842608ab081771ee405d425780ce063c0c68d75023e3cec3588b6d020203a49f280e900ce03140c784d900ca51ac43391eb1fc60a647678a06844722cc89a85eb00c21d3c010923324da438c37e8e7e831b03144598067031e1d3c35883550446063412b80f30f7205cca9d82a9007e20ec645863f0ad25a04721885f00be37ac1d74257831a019c0c780c5044635d41c8818f018a019c459874f20821ee40b984511752115a0c6c067031e01840628065161a22cc79d874f0d6206341728b6d1d1a212c0b98591007e17e412e81ef23e632bc7e183a3050206742e8805b17a22752111cb0d11661d3c93692330445063e0c780fe847b08f41958234847b28644d989e9144e1ccc64d418f831e298a0ddc4d50026075c14f86fa831f12bc03280c5037603a40c7839d00ce33340108431072e08f42698ccd02da22cc359879704ae0d5c5f4423d82da22cc2398d9708f1063e03280e9031e0e720e0c39d01d1063e0dd84af018a019c0c7806708620e5c26986b30f2e350412b82db0f1a18fc2898566831f22cc25482e5038205cc720818e838321243dc802f038208f20c7c2e50eba2124459803f031e16446b08c8a86af10240b688b3105e22f4228893507210b6e6a088b3007e544416e825d0f7240ea154c45708a610141c841bb81d20194062806721aa3c2c521418f8f721d745b686b3225d048e3528288822313ac18540f58e9e048c38d409990be4aea032c06700ca0314257826301ea026400f8b0d09fe1d3c3588111007e287c1c781bb09da0b6c0c782a885b7184c30880f117dd06ee0f7962c82231d3c35885910ca214243098f3b01e2128c01740998b322c343a786b10222007404c8f3509da128c01780f10dd20b6c309411180c22c340dd803f0fee0d5c3cb87b90f5604420ddd22d0ca24ea40f591e881eb098c0dd80f50a1a2c34358874f007e287c2838509055203c43748f190e36452c02f83b685531d3c3dc85b705523c3a286c74f0ca2142635886130c2203c49f68ae28a0f1d3c283803f03de1fdc7e187b91e321ba2283c6510e9e494c30980f10f7103d658681bb09fe1d3c35885990bde2b3c07a8f35094613b401781710dd20b6e328852481eb17bc2cc8b0d0e9e1ac45b78baf003612f4280803f03de1fdc16d86e301e913fe27f850588124a8a27fc8b30e9e2c3427c81730f72210c4228597222113e645990f11a3906ee79d85eb2466173473084cd010606ea26cc74f236e1e5c3f8907d1cc1132e24e8493126a381c07894f11c2503e67cb877080cb298c4ea806501f108d650c8235144d0ace8c282b282d7381401f865502d602742b542b3856600fa211c5990845019652d8067018a12bc26c8065072e132a279c9b70d56293226cc6b30f2e4614a8884d904c6350211ac7330d4a1f8411a44f18e6a1ccc4da44efa87603a2275ceaf142d019617288b3101e1ee40b990f100c90d563cb8270868f1fac0c340c5818a03fa17ac35521ae3ce214cd0db17d5031652b80e919ca) (ReplayFast.packedGroup 6 0x19c01a800f006201844f7817d8002435c4378a43020a05f2059c00127b9027672d86511f8d019e000803501724f740ba8a54806b27545318067001e000401a81570126297a01ac00f0062081405c8431013641e40c7943b036e11bc059910521ae3d94692809d006a15ec670403595be00d204ed105000259b44329037013906de007803120f227ba0c7c00f017200c410286690862132403091751eca290c0828fcd2216242477390dd2bae2672033c9d514c6003c01880b902ea071c04d80670127063c4f740678136003c01880b902ea094c0e38205086206dc757806714863d94082910b01263f34059803592520b440e990d7220a00d20e9c5a913f1019e501874500cd06de1c58753099a06dc16f926c838f1d4c358885f03e2080c7389651170e00fa0c7c2f11a463d940c741af858a219c13d8db8835740b48a1419f8026067c56f81a38af6219429b8c62833f499455c8f0d10f5019e4f38a0521ae44146928066831f441486b807081c31934070412f9212437443d887f015a04bc93240b9817203a2088cce5022102e607f80b88317435452740b993aa003c05c81211c12055e834943a817327540ab8a570002298c05c8a5e82af003c6ba8030817327bc88290d70171044686a8a4681733d94698814080e34a1486d8ae080cf3d940828fcd006b499404e400f81d2296c4ea80350242003ca1d806714c6074c09e4067806a0484a1d811101360cac3e683970e5a10c443d887d1e8e19349678b9480bb359c565403593aa296ca1a80670d8a026c00781110172067c7b2872d21b634bc56f894511ba10c41cb815714c627bc1788cf5186a38bc594818f14ba200c08f805d0e62100401a818a80bb237446382f1119623dc470891315be251447c81af00ba2cf482f8edd00e23d44200419f8222003ca1a809b02ae1f0c3e2818f94c62974455840b264502e603381570172298a0c5cab9057e206a0abcd2f0e5a436c7b287cd16624a1443d813315be4b3c55c41119ace298c04d943505221f34598887b07ba18fc1678a5c80bb0bc456f872d01120172082cf651f9a442c56f40d7826625144ba927d07fd02e60e980b881270e2c0ba929d00ea3e1a032c5d5134e14bc2f38eb91479017647088dd1226017200cc85d171a04f2007c0e9001e000421880d71602006403289d914e629dc5ee89f3137a486c4cf82f11d5e4b0ca0d8d23066a024c0488947189233d435388c711ba219429a89ba80cb2754218800f01ae00640d4809b1602298c76a818b020a1cb43e68c4f16620bc4324864707f6348c55c8f6502ad006600780d71602019c3628001040a00646b389d500ca29cc53b8bdd13e6267c86d82f1186a348c7b288e111ba2b7c489808900bb06bc02e88c68113077467a8335012645da032c1a90033081400780d71602000453180651d522aa44ec89dd139617944c889e110f62cc41fe83fb0c8e239447488cf12b60224747801926c219c419780b080cb298c102843114ae3abc698809b1eca296c39687cd1662019472e83fb0139035e07f80d6821b2e3452e40d781ae2752082c72d0f9a2cc443d86490c8e3d946988e5d03562e5206bca630136295c00093991eca10c4757832b1a62296c032cfb70e5a1f346278e5d0c92022456f8b9512b20a749b0400f81d2003c05480010862035c6e7806510ee359c4ea810514e629dc5ee89f3137a486c86d92c305e2506c7578d23186a2384013833512922574097894708021bec01a8d0909ae12cc267881e820b10c400780d7015206a4032cdcf0002298c03289d91c8e29cc53b8bdd13e626f490d887b16620bc4961813307f6348c37d8c551ec6436c0814065800204147548aa913ba272c4f089ad10f62cc40ec86490c8e0fec4748ab912b63ac472e806526c22b7c2bf8635021a21a2082cdcf020a04440c5c9f713820bc48828d23258634a40a0cfb709cd044639687cd166221ec32486471a623d9472e80650356378a082cdcf00022a244fd89c50e6a0bc40ec941b2586348c1fe83fb18aa139a06bc00f01ae50d42088381027a45c43fd8cf303f9035e52b8a6313aa058c69880a90862003c04d8f6514b63edc39687cd189e397432489b91bc6009c6fd81d712ba15fc9b0400f81d2295c0d4800e8137000452f400f801e0484033800114c6026c21c832d061a0c3c18b810506821cb4598830905e20ff41fd887b0c8e3b2455c8e8f19ea290c335866f15ca155435388c281372754000835314c60e2c04d8e4714e629dc5ee8b3107ba3d7c40d409d95be3434177409ba67e003c0008a63086202a4090809b00ce3b2412a8a5f1a623d947db809d13ee441469484e6813b1f345988c4f1cba022491089ea8137019c00085d50bb217845218eb904aa28e451e87cd166221ec032c66f1d1d003e1c5800100ca359c4ea885d0822453c277813d17ee4a946608e79100600fc35f889f0a3a1e3404d800f14864354802409b8d7e0e0a032c9d514ae03a4a1d8163072e0274032800114c60cac05484310222095459a80d70f8650cc9cc809b0542290c3178c028223058c2648ec91486062c317800114be296c4348555062245b2082c30f00020c5c3968a6306de10a4747845c813b000456540658002298c032923501d10196033800114c60cac21880e928760e5c0328255013a035c3e18e470136))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac0938ae08527031c16582931e160bbc03542cb80d60b446b34211a44a0e720ebcceb0001031e06381d70e6a296a0ebc001052635cc4dc41d38002075c14640c794b600041498d73086201ac0478817018e074c79482cb14ba281c51887d9133a27bcaf3949d13720fcc0ec801304210b2e03581d31e520a4c0478d671e1606642388a5c83a7000406382931ae601ac04782cb140e295c77f8a5d293a26e44f781d903a50b2e00088a91ae6023c1bc885d082245f4b1c81cf1b0a4ad43e1868a818f0004035808f059630c452e86a5018d0b2e000838721260b2a177cd6705bf0b7c86a8a0485bf219487c83e085b74894000429385261682168c8650c3e528a149c06b011e0a4c1688f2905b5031e0358f29018d0b6e7b980c79ace066406342d185260b2e03582c58222359a149c29314b5092e12587768527000404d843100d6023c7b98d6705260b1491c88650c5218ac43382bf078e237448882cb1862110459089ef059f475c43942cb87320e6c42a8c350b5a17fc3bb8a7f20d6270a162c06b1ace0b1442687270ff20a92162c00101360b941c2806b052622a4218808f1ee6359c43286290c56219c22783dd057e0f1c46e891113de21cc8eb8b2114b10afe04d8a0d05530c6c7e242938002023c6b383791e52427491c88650c3e29c48938a7480d701ac07441fdab0a1a52035c5a100d603a20e9c1df29ce4d745a5406b80d6298a05dc1fd03a501ae03580bb04a7281c78f8a5e8437128401686b30f422f1c149419f8056067a035ca070436094c00080bb01ae0de4035802b005242e48bc807b953601ec1548521165d0aa65e1942a80d7000406b8a070176086c154844b0a5601ac15c819f8d66067c28c82bf1f0e535a15fc03b0ca2443c25342b984aa297c521942b2ad63b3c72a82b58a9a37da035c59300d60aa4000942b0c7e3fe40db90b88553000433485b10046112c295886510ce0f1c95f4293800231644c4421b8176281c9cc83f513de086c0dc8ce51c8d086e00080bb06a6281c06b8379017e112c03e86b31f0e067c28c878d25664ff46c693b7094d01f652d8a5f052201f453a41c7800212842e890a10b922de454884f5091251a205dc00101ae086c0bb80bb052635cc86a81c6852700040bb88b32282077414982a1800200ac01481730a150a4e000817703ba022c8a0837911661ee41498d630c7e21ec3e188430dc20c9402d829da012290a149c00108961ee40bb81dd228235cc54882930332358c2a2863f0a0621ec3028625292d0a4e000914106f2358c2a285170aca4b642fc8039013e0c0a0eec00122820de46b9875b03ae00740ee802b2066444c24992d9097213ea05dc00101ae097c430946b0f8602ec0438e64817722cc14984a127b602ea149c00123de216212fc00111660de48a08dbd0f72112c2508a910ba21514a34850f25b211447a0844e84a719a40a3411d8002008c12987b904ae1744850811c84af000424c86e1212d047600086eb0ba20894a3485970a2a3d2a011c00102e6021c08e85d121fe008a129c0010f72262487186b7214251d42e886db163d086e10d810d90c2035c503923d14b61f5c086421b8002035c0f488b3228207f410187b903ba358c31f86510caa21ec96c803f0f860b7415a82b10571080e00088b306f200ac0b9911321e24b620eec0011ae6075c00e81dd0eb6450445987b9089631dc46c849d05ba15842a28563102907f6000914106f236f43dc844b09422a440f6c545262617420f4c0d703a64d1a0eec00106f21d6c8bc86b30f4638ec79a802f0926097a0ebc00106f21d6c333880683a700041bc8dbd0f72112c25085d12a824284992404f809e27120e3ca4b1ef6529a0dbd5950c2502fe0008379005202fc19f84e4833f00b43598f870a3248220c9c0010f7200bc0e287a30dda58ec727418f9ae600020bec7cd2205035e06b80e882af0b2c503414781c227ba097c0010bd232ea06bca5914b6035c53141219cce1c7a082c001230a4b641bc8dbd1a7a444c0008519165e1b4c19240d7940e1c9c1658fd70d3a0c6c0a380d681f30f7496c887f0c7e3f7a070c3f505f231a47d58b571871035e393869d06362194433922907924afc2408beb0b66429a05cd38f12c20542059c001037e06d49cf40ad8002198c6c39469217102765128a23140228b451087271d9e051a04dc3050001024e8438070800303a44ea8ac500022872041c6b30f4214648c2928080d71e841dc400f8c7e03e2000c00101721be4007400181d200044ea40678ca200d62c68ff8800300040908e0902ae003a018c3f920a1000653189d500ce003c018806b0002018412b400180d600d403380011e8a34bc52f819321b63d9456f899d137228c400980e1010501ae05c8669006a019c2188093013602748ba8001133a27bc4378a4321ae4414692810500d62ae42a6812e813b026c05c866908620cac8ba800121762674521810500d6442c484812f21ba035c056887d02624992049c067006a003c018800100c22ecc6ba809b1e8a3d944ce89ef146226e41788fd3220a34940cf4083a4ca2ae443e8f110525019e4ea8a630106026c033809281072754531803500ce026c0c789ef02fa27bc01080b902ea003c01886b10bd617342e484cd00b6020c2508b3d005e067405982632aa20274862418f8136) (q (ReplayFast.packedGroup 6 0x145c3c840c58c4a03120e6ca4113922e6c4d540dd81ba1682090c395000103766b383f3018e01041d180dd0ed6048416c80010d72217c1bc8eb309c60ca4597877b055d048600080dd1ace0fcc063886710ca10c402085b118623bbc0908669039a0f1c95f8335152e29044e481a313550cd66b383f3086203740208eef024219a42d8838c839b359c063877f066a285a06ec0010136359c1f980c70efe0e8c4328867022a0104102807f039a03743348401028e2a1452980571f9a25f2200c09b10ca219c08a877f140628145068fcd07ff121c4be41cd80024b3420781cc8747359c020835d07460b621fec24d13f50e8e04d804106ba10c46b383f3018e1dfc1fe83a30f86109443288192206219c29a81151f8a48f453143fd800201041fdc35708d90fce2d08d670eda0fcc08d8a63102e0ee208dc0011a7a359c1bc8a63064603e408d883887e7010440b8d670eda0d741f8ca63077301043778a07049a27ba1d2c7eb18850e8e00086b906ae1e3c94f90fb064e021c9539468849b0be4126435d80020de41ae8aaf01c90e6e5748040818f031c2d040c380020dec06143818702297a1b7c6f90221031e02080c70213359c37c8176818f0dbc08480c700820e6c1d183a505b10ede7e88000874b35d417943a3873601041d188651aea0d8ca4d43a387360b6400080c70212112402086b90736217c1bc84fd016e0d54271832921662cbc8d1851f15dd02de0008379016e0c821cdc0010212031c21880410b62018403f82f31dde04843348a63071b22b44338865028e0cd604d8a1313ce2834012d10500490426063838d065e0e3408482d986c60372084c00100820de416c8041018e0cd41c6886510ce04540ea8a0714be0e4454289c9152629b4529810907330c0413e4391878e045452e838f8f8e30b46b4839b0a6107563ac828481fb219443381d51fea0f149dc80fd1fc90e3619a80c70082036c1c5c00110be0de464c88588707281c1c0cf1f14c50dfe5318ce514163c7c53b4335866a0dbe063825384a6298a1b6cf1f140d0cd619a812106c719a4503814714c5037606e81d486af1ae40168c74866b010419a835706c60d7216cc2d90db10d8e063832e86bb00041bc885f155e4b64577933723fa408c0fb803f013e051421f43578082217c056435590be35b219ac0c7065a0cbc19a434b8c4a0cee5038a531e3e293a19ac001051a01041c380e5065a2194033949a865f297c432862513e2294a196cc3100010c9600086b12c350a0e00085990bde0b541c4801b04d214042a1830681a300042cc87550bde0e2400d8baf261620a425d82831066034214dc0010b321d542f48b1b00c204bc35e81eb04822d7c2e4876f09c22d22141cb0d255200fa0cdc0010b321d542f492db0536173445f812f0caa47540598bc703d62c340cd82e1050616da188c5990eaa17a458d812f00021ae403081eb036a2d7c0cd82590edd088e32a8cb6818f031c2d041678bd216648518f6d0d32059c2fc411f800207c41bd833a818f031c02086f9000201040638223051a08042cc8755023e1ac4b0d8f35005e2194645863f024a189480e412580021d54358961b1e6a00bc0b988b30402459c8788b0d007e0b74825411f800201040638223051a0804092886510ce04540f0801d140e0f1c181811f22ce18943148a4d17d6294c182cfe328d50c0e3aa8b0d2082338c1d282dd05c600bc01f8543176d07860008ba516c24bda092c8b304021fac09281e11a7a21940b986251b06294c5028f9b13d90806000820100fe4562111c0c700820c0c06cc00111660364100806b06f21ac41118f351b990c0e45980d9040200043aa83791d6601ac42f8ac906422bbc2718aec818f03fc06342f58fe63aea063c5a10082031c09082f1800201ac2f9875510be0444142801d10522bbc167d02326bd0a16826800082ff00043aa83791d66217c35c8e4b142a026425d809f15dd04de4cf8be51335031e02080c70243281c06eca6314ae27bc6808ecf1a4e3c0477f83f51f562b7c7bf40c7800201ac3aa83791d66217c030904d19324a1c50a81c9050a04da035c00107c635f2020c0e900820634035404180821682028c00106f62eb2020c05105e2031c03580dd14be281c52d8001012209540908ecf1ace436c4f782f9186a26740bf818f0ed24c1c080808717d62b7c58a90ff0112438c02088c082ff29744328d990bfe2ca206ec2f11e16014604d806b018e0bc40908aa1086216c43348d6700a2297c86d82f51d9e024406e8a7d134627dc51c886505f2179c433862b15be2374484857511ea05846958073002625f4686904481bb01ac17880c70242297c21882f51d9e359c86d8a590136219438f854b0c562b7c46e891113de0fc41674091a5b60002028c001018e2a8403582f1024210c42d88d6709920a3486d82f51d9e0c0c53e89a313ee219417c862b025e2fac46e817f12a238bc66e8855033a1a847ca832701ba024402d805086070bc42f4836314b10bd60638aa100d6359c86d8a0f141a1a7443288670c560afa090c00111560de420882a7089d032e00080cb14e629dc0908a7085e303a407f806a8597424c00042938196295a093cce51469031e07480c70526296c3998a30818f031c035808f1ace0a4c52d8a0714ba28c450e87d9168e0efc7968ecf0c52) (ReplayFast.packedGroup 6 0x10c407a811110ca219c67288b30c5618943148a4d145e294c50289b700620f1c0f3829913363f8c1c381751ca221f207ac045018e010405e818f0042219407a88b3019e17d48b3919d0f7205cc34986990c7e20ec6f5845281eb0114063804108560ef46ba833722f62b1c63481cf0f8618fc07a411d828a2bba06ec74f0d621b9419288b3233a19540b6822316ee00ba06dc1fb00721cf42098664817b000402080c7008a3cec3a78325005e2c540008f3b0e9e0c94017808721fe553405e919d02e6476205ec0010e9e0c9479d802f010e4592053c0011e761d3c192802f010e43fc08e832321be1732023c74f064a1fac8db8e5f1c763a4483e91e10e35011604d80a701b6359c05e804510ce21941578115197e18a4023820501ba43e41e38a2327a61a7c969824b23e9037604d80a7017a0114063877f055e011c10280db1ace21943148867197e04545008a0d01ba416c34f92d3030a060c10a8854808b0abc0228047818e34b405e80db1ace029c432862b0c52219c65f804721f20f1c50c8a23136623746158d8f034211ec7178399118d011e00080a7017a031c6968867197e036c6b388650c5218ac5008a03141a26c406e83d11b1e06740d088dd08f638bc463827d008e01348a880af1329011602282af817a029c06381d0808b010406d80bd1ace0b444538044817b02f406d8d6706de0102128c379082245f47ac8d32817b031c05e80db1ace029c02086f90002219430f954108ee4d3a125c5ff049502f600080c70082036c0318d2d0b6210c46b380a710ca18ac30f86290486219c1e388dd1196094447a890b055e295c61889ef05f2058407582df060a0f741d580bc860b22a43f992d1220e1a0490e42df9a5a17342e4805b08ee363c51b89bf177a2682075c09b1476269485289c280c7000403f806281b7029c06380eb0efe219c432811501b60ecc65f81d126363bd43e38c2d0b620f548818c15103217f499640db81d6219406d834b01d6029c06d80c70efe59f44338431048621941c88a5e85b300041bc885f10220394b29917e819b000410280df158e21f406683dd2599037e04d877f1cee5964b36910907fd033606f80cc81b7000406380a7008230c406d885f06f209445d690b9259a4b7ca34840f23ed036e07580a701b509962368000824f1dfc5478a3b104629d2075c0a7018e03ac09381d190ce32fc0e883bf1432288c61b8a1a83a3283434f9204824f049c07580a710ca18ac4338cbf20fe285c500820f07a20a62093c0eb014e031c4338cbf10ca049ca228147800216c434f8d8f041a11dc3349540824f07441df80ef94321cfc51140eb81de21948f380ef018e029c0758d2d03c610c4121804110ca049c334824d028d033e00088b3070e309c0ba82dd05c643c4228803f028619540678d6301025562126c00106f245046b186550ca246fa0f1c0571b29049e43383c7079210ac7fa938307961a7c5f1826481d7000407780c700820e1417281270222078c0758f43003d078e00088b300821d5c1c280c70499049e00080410eae0e1407780c7050a219409382bf11662fc48b38d8b003e078a15fcff50e7e4e0a093c00100821d5c1c2820501de10c405380c70dde090c43383c9078e049c459824d97e24bdc6c5801f02da078e583883c824f026c433886507960cdc2158ff52706363c24281e281df031c0938d2d01de10c440b80a700821bbc432862b0c52090c43383c704a22fac5318031060a0932077c817024e031c69680a70b6210c402088670486094453180ef10c90946000885f244a0942157c00118623d12093c0011862049a077c3c7014e045402086ef049a0abc4fa8edb01c234a43ee87df01dd0abe1e381150d3e099610690151a4e02545f58fe3207d093612689f884a300046968379250e42e40ce805b049e30ac51b89bf17362682127ca3b134a2e6c4e1424390ca219c08a8a11141a1a7c80a82be824f0004063801f014e01041c2875705ca03ac98b8243039e06740938a85148242045494127814e031c09381d122f609420e8ca030e7e2832093c0dd22f627e461589f481bb28446158a0c814f0e6c05394bd024e0374432862514be3c7c0e88265136107460208127018e03740538a5f040a048416c4127814e037416f808f14c6029c06e81d1102e1db45039413077200c431482db133a28744dc83e5077e049a0e8c8170eda01046c483b9105505560e8824e824f2d5c82d8154814f03740208127014e416408840a7824e029c19780dc824f000405380c700821ae409387fd20b200ccaa04127814e03743b6812707060aba132c09b04922832093c0010136029c06381270ed6010421880dd10be0de475990b900b6021452f90db10ca219c3158321033a07241378fc51e3e0732093c0c7014e010406e820504ca0664200838120b2049c06283a918662962132c04101ba099482c817684cb01041328205014e03743b682af14c60b6678f809b00821bbc50682a313cd0996000807f10be241c5e2846d0ffe00b4289879120fa09947e58050855f01043778a9707fa284a053c0dd073a00041578d3d010e42e405342af81ba031c157808b0332290c518904f14b10abe15780a78082029c40b876d07e10abe02082af02ee0372157c00106f236f43f588b3186245041aa94631e5e42e4132802f28d2))) (q (q (ReplayFast.packedGroup 6 0x8c1a7824f04be095c12f85b10cd204147b98865041a219a037c02300620d3c0ca824f04960774128917504a601bc12bc9bf06ea2682129c001049e080c16e82e3036e00bc8b3803f0a223a2c253406f813648e412888b30cd2008c1a7806f10ca219c08a8223089e16cc31b83dd081a4b6443e81b708d63dcc50386d5063621548fa8375060208aa128c0010bd204bc2e485cd09364e32127c001228222cc0ba8f070d2a06de32882cc82db30c41ce403180620b940ca88b300460d3c0db827302da16643b082248473268c1b089f683d30004ab192f7160e0adc8e2416d800206546b981b7004600c417288b3069e213400f80b525ee362c0b68b07085e2d9c15b8239088e34d20dbc19500460d3c5f84031832a06dc53180011ae607a40009141116611b42958a0710ce0af401883c717d64bdc6c583dd10fa1f0c7f1844714b906de0ca8023069e093c0008bf11166362c96c8651036d093e0008d730cd216c4236852b10ca219c95f83c704f6283c8a48a0c849727241ba89aa844b212c5d1844e8447343c10641fb93da0d844cd41b78406487c00081b7114507a643290d50c56281452482bb149506560f4819503f50876191800083f7008c90181fb1b75065600081e91ae6065453181fb83f6295a0cac023032a08564ca836113cd07ee52d8163086202a45038eff0fc6349c7808ecf1bc5077e1ba89b8839b026c102832b0862008c0548377126e281c77f81de832b09cc0ca81a393e60d844cf41959dfe349c0d1836113ee06544fa41a39a4e3bfc4d189a1032b458c99441618eb633b20aac9bd06ea267a07ac58f0fde211a070ceff10ca219c32d93b90c660f1c69380b0808f000432e807f008d031e00083791cfa455480740b197d637dc8454023804603a2022c0450001008e01185a080e30d445e58660808f000419f92f3003e31f46324045810a43fc2664041a19e01c2011c00101c219a4011804708620114063804102aa359c82c88ab10ce219408a86250c5235cc5268a4f145e28144db8bb301ea3b3c4658beb15be27b448582f902c2022c058899b070e05d48d44155808e008c432834b02aa068c00080e10046011c02080450d62217c1bc90b9032a0c84aca91790dbe3bbc1e783d72166129c8d1894d166d05560118047065e0552058c0130aea02c414f87c9174d05560aa81a386c603820aac001018e011c02280410cba2ecc07080230862217c1bc80eb06ba219c432811521720c8402d819d02aa0f1c0ca824f034607340f9c115071d068e51e89c51736269a0cac00106f20c840de81c50d62039416c954d0f0a1b84288966682ab026c50b8a13140a28447e687c7020f440c7e240eb80020cec53190b900b6402418a8f1f28fd038601182c5008e031c011804514c60d4c1bf80e110ce21941de9383078a0f1c3a28f1301d60f2c7c380bf066e31a4563917b1c060fd417c854d026223a493289191202247c10e8155020d03ae3e38c2d1ad23b1c2a683f90329038600080470046031c1bf8a63008a010432e8bb301d621941de83c5066e3c4c6348e030a9a04c44728f0501c103ae00080c7008e0114020865d1766008c1bf835314c602fc1ae844b0a56219443393b9077a0f146168d690a9a383a011c0eb00821be40238253004503d600088ab04a1008e00080eb0cd2031c023804500822e145d985b11ace008c96d80f51f0e2194433811503464b8c2a18214834700040238d67018e01140208b85176603d44328867022a03ac0118f8725b619a42d881f30dbe4a1c50383c7257e4cb40d141f38d622efc21d819d0a564afc1e38279140626c46dc899481eb000407592db008a01040638047170a2ecc6b380230cd216c4358898901ea07ec0f98a9110ca219c2508115271a0856017826f257e4cb410a81a38446089440c88af01c227240d18a40844b359c0708a96844726bc4c989fb034627aa10aca17142638ac50840f581ea00020f9c00128d2095c8cd8eb5044a0c7c28a81f31e9507ee00086b113120d5c59781fb005e148412b825921521c2441a40f5a1fe095c2e840eb81d6011c1bf80452a160102075c001018e011c0228041170a2ecc2d884311ace298c4328867022a03d410a86dd0dbe17442e48b7f250e021c2ea8f870742059432486330cda191c07583c704f2284c6098a0281d7026c07542158002026c07a8047018e01140208b8510ca219c08a8d6714c616c42188215037a43fc5df8b7f250e021c2a18ac3260e0dac1d0822302c90856000814509321b8c84b4145aa82000207ac0010136011c063804500822e144328867022a359c53185b10862051407a8215037a2a4487f8b7f250e12840438ac30742059401782238c9218cc336864704de03ae46e8beb1f8a23d4472903f0fbe03aa10ac00104ae550207ac0010d621b9c37290e3038a06f425080f4828b00041ab814503f6095c57f90ff0e12021c953883483f7000411285d0828b000435886e721c61e8c0de80f5a8d255348b240dd945e1d2c4db40db93921d2c52040bd81ba1ee40b988b3031e0084067916721e200fc16e845307ba360c31f887f01e9011e0008041008a031c3a780bd162e036c02340f580021d3c58b80db14c503763a786b10dca4fb406e40db831e1d3c358885b1152210417a80da808f026c00080bd008201140c780c7008e) (ReplayFast.packedGroup 6 0x35e8c28a5c818f269c1ba89c480cf00c41974035800202dc3348031002a02b42188023015200d4aba9203023a0a34a2c80f8806b008c1a7801501ae02dc01888ad015a039401e80670616294c86a81b7230a00d40f1406781d200c4056832f015a02dc0188015115a035c011834f01ca019c07e8a31018e2962086c03114bd03f65279185115a26dc5248a4d2cb2206c1059138816f00540568023016e061c0aa813717ca0dd44db40b781d2008c0568031002a523c5658a63016e03f2056c001002a008c1a7832d0496061c6dd8dbd015a112c086812d1aea00c45d9852b0436281cab5942b14be0fe41fb8ecf10ce15341e48ae0825b000493f812e821b00040568023069e00541968dbb1b7a112c2509541000202b4030802300620054196824b02aa0d3c6dd8dbd0896061c6728a07038e3e1c03e40ad802a008c19680311b76092c066885f115a02b2066d63f06ea389a058d0b9000100562188031004608140588669002a0334096827301c207ec086813b031e4ef40b288650e72132443386390c6e0f1c7898d0d15be206c41089690fa616020b2c09b03f603843bf93bd10ca219c31c863712fa121c0fb8c92825b000406680b10cd2081421880a900b2063c07480310046100453180f98136022c3bf80f91d9e3c4c78f81651f9a3954470893906ee0fd46348feb14622964096848712fa33520b2c09b1e3e3c4c767877f075228bc524886707922ee4996882081f31dfc51e8a81149e121c8848ecf1caa404a066c001002a02c43348031004616c4048827301c2043409d886510ce0f241e38f1f1d7a14ac236401581d2298c000801501f200c40b280b122ea075419f92cd040a10041ee890710fa297c78f918510ca219cb2c863901990056000809b02ca03e496683dd03e20cfc42f832b040a10c401180a900b20f8c1bb893911aa00540188a630efe022c43e87c30e4212b45188a5908fa290a0b2c00101f24b3420792df10be02c4011834f01222eb48fb951c821b085401140f981a2043453140b58a5600c4075819f14c60ae450340b1831e10c410280f902ca06240748031016202d41bf816e816300c405883a082df000403f83fa82cb000407c828d024f034c01140b18062298c780877f0486059477f8ecf1a4e191c058812681f3000405a803114c64b341ee8a5f24de35a407c8a5c816b008c05a80d101a727bc1b0899c81a3000419f80d6816b00c453183cd00020cfc01895a3039a03a2021c0010eae56f40688d3d050500c60118043082a00c4021948f004500c600080430062008c1a7875705ca034c4598bf103c2007c05a81e91095034e0188023069e0364021817f01d2034c0d185f702de07720fbc36113d505be0008b4504c9034e018818f02fe0b940fb82032cfa034c3e18b0d10fa0f7464640d382de00c40c7817f03ee080cb3e80d30a7a09349e1800081a705bc17280310eae211c08d817f21a6008c1a780d9008607dc2f88203005a09ac01580e9044a05a412680d3255a091c08884a6849b03a40888b2e844b1d5c01f81ef1f663f0c1ee92b722d6185443f416f800200c40c7804302fe008c1a7820301b21d5c0b79473060d05be00082e5108e166c01e8b0704da23bc0b786ff005d080e00083a52b6634f20fbc001008600c40bf82e50eae01fc0fb88470f862c3464683dd10fa298a0fbc001010a07b4451859b02de2c1c5dd41ed800214fcaa0417f800200c40218023069e0a3407081a302fe008c02181a301c207765f281fa838346c4000417f8002036403f846d0002165424d8ce503d90476169835f0681046e3fa858b108d03861a083610639036600081eb2251035624b8c728087008c021834f006249140008757023e07c496692cb1be2464c0a1914b07c647e2021c0010062217c02188b32282077406a874f01b20a843dc88431ac61fd408e8b0c81ab07740188023069e010c10180d506aa00740c380e1073a0932070c00110be05fc181803b081e2bbc889809f091e12ec83740d583ba008c1a780430382093a021ca63006235d407481dd0062080c42f8023008605545038ce51dfe3c047678adf01aa2d5c070811b06b9035600083dd1d9a2cdc2a382ce808707740188023069e01ac08881f710fe0004101806b004217c402180e510be330406a8c25221e185206ac0010c7e010c42f8cc101ca089406a8e79235a146c2534225800220cc9db851b0c2907de0008023069e03941f1885f07ba4cdc59b81f71cf212fc2a3851b08ea12ac2958a071c1e219a101c757050907761c58030830f0b4c1ba831c815b000412b834f224e02b4037d577138500c6018806f013b1054011406f8062008c9228031013a00040c3806f00460d3c4c681d714b629648d38a30832b26841b98a22830f00c4037800125b602720b6cfbd1459055e4d183731449027699c802280df00c4037809c820b1e343c781870a32147c2639310813b4914011406f81d201bc01894a080df00040188023067e0b6c999809c806303a40008023006201bc082816d1b750416037839d020a00c4011824b00de065412f825702ae296a082c00102da01be0008031032a008c0378dbb051a0084067c0011862033a037c00100620654011834f2282080c127824b00de1cdc082825303ba1ee49c987c31682358a0eec001228222cc3b38224820b)) (q (ReplayFast.packedGroup 6 0x126ad08d9a805b005407383b527920ec45ac842d094e050c3c4802b8f1614843c181c124ad00a60009495268d009600a80e707620f7420c887f007e18fc0ae4021800200541c380212c2e35c416a8323005620cc0128d67163a2cec205800b075e05a468b844c804b03a400083870646016c618802500520a74000801500420b540358001004a00a400a802105aa30c41c384310152298c1a980c500b2028c59a8048805300041c3801500420c8c6b88833005205d413193a92a223c8c01f402980020e1c00a8021064635c441996170a2a0b5401683211016125c23a8a6306a613949348169257200fc22784bf216254aa012c00118620e740008021002a0b540e983872c2e0c8c6b88833092e1eac639802d0642202c42c8861000235c41c3832305aa585c0168321101620cc24b851508ea381c8c584c480430054010802900c60094074406380020e1c6b38b3b08160ebc87d8d170652113404081691f21009600080210052005461880631c4200940c590d5013626dc5298a4900fa0922012c8650002026c014801500c638840108c31086219a4012806f15023f3454288ad072e18e403a88671cee041a03ac09b000210c400a8c31004200a403186691c42009431c806f15023f344df88ad02ea0e1c1cb807510ce3f141378eb1005e1f0c28c8b11225501be0008021005200540318e21051a30c42188669004a01bc51888ad10ca18e404d9109090e10c400a839710ce39f462d897c80df000400a802900d73884146806e804b22b45298a4900fa293c4f6886510ce026c0124063800200840148015186210c41a98059051a028c0319587188e026c4568431002a0e5c884886717ca219473e81151f8a069c4de4063813600541cb89b7145e291c1d48a4f0e923c0431a8fc510cd01660008387080a113c68b8e068053000400a8c3100b2290c03582f7061200a46b3840b00ee018a014c001002a30c4521805900d60c242ee83d900420bdc3bf8387078200a41ed805b0652067473e402986160bdc0148b23061d01ae0008015186201ac6b3840b022201de4558f2a80d700046188a4321aa000404d802100b21dfc00a8c3114860814218839700d601dc0f1886510ce18e431b8fc501be09ec881965f150101de010801500522b2a035c001186201640454029800201dc957402181d2000400a8029163a30c403580211a5a02b41ce80ce815b10c400a8397013a02ae0888022813b026c43288671fea4e0c08a93b90d3e0c6c6068fc480df30c4045406b800200540148387186210c4146840500d6388491c806f1a7633cc895406f813600541cb88651ee6219c7fa9015022a0aa2014c00118620e1c02c8bf101d2290c102802900630afc43240298136219c4328be51fea18e431b870512f9008e00a80e70762298c1ee84df10fd00560008023005200c44c79295067e0052033cfd50001005604e806f000200a403380230062065400a9295069e02ac3bf912725261b048c140ab800200a403380230062065400a9295131e0d3c58583bb02ae1a7401a409d806200a4011833906e60c72037c02905de0052033c015011e008c0148031032a4a4c34f834f00ce266439f803480cf000401180310052005404792930d3e4a544c7834f1616019c0ab403181d2000400a803125b600a41774031805200546b382d101d100a601180290062077c4ce403181d2008c0148031002a01bc8d7812b00f901be00a8031058900a6074801500520632031c5a5029a0c32014c0010052008c03192f301a5018e014801500de018c37c809c80c7000400a806f00c6081402c809101d21dfc00a8d6703962964000809b10ca219c15e86292a8211dc4be406f805201bc093409d8046038400a8d6719ca068a037c06f01220a4a037c029002a008c1a7808f1ee600c411c93bd00cf1c9c01ad125000100c60748015012203fa014c001067e0054000913b213a104406588ab054e426200ac023002a49140008023002a00a494a833f0002008c00a8029252a05b4018803503e24b3496581d51be2050c8fb84c11b564fa201ac16d28aa0dcc7c54029802a027400a803101a202ac16d80e90002008c1a78ceb002a04840e840158062008c00a80670496031c05b80291b76061c78f8eef00de3b3c43381f310c900a60118031002a019c0638ca10002019c0568023002a01ec05b80b5069e00d48bc8031018e36ec0c3824b1d9e39547e68f1f0052067cab582b5285501ee4db8375133500a6000844b005201ec85c40b7804626541ba89b0816b008c018801500ce031c0c3824b02aa36fc5034067802a008c033948e80fb0bb44db406781d200d403e802b015a00540188023069e019c42f80e5198202d40ba80b7017e03ac2c48751097a127427b40bf8ca2144425340b7a76e46b491740b580460d3c03380e50a8e00d403e803114c614ac01a80ad06fe281c76780b5148639546fb8e7a816b1e841ae406794c600d403e8067015a02d4018810d06da164c0cf943316823fe203ec001089600a4aa64067800200d4333803114c60d4c05f844b005a297c0338a0700fa3e1c78f91bc80cf0054018803d05d200c41a98a6300460d3c4589398806b000405680150062008c1a780b7006a092c0c38dbb019a217c0338a071d9e031c432886703e6035c96c8aef23fa408c07cc1b70c25) (ReplayFast.packedGroup 6 0x20bfc09b1f8905d6893800082e3109c000416f99f200020b6d24f000105ae985800082d34b2c0004165a59a00020afd2190001057604d88e282af36f4000415591de00020a6c3790001021e0438000810b021400041438642000209dc09b036104de04d81ac82630c9c000412d86520002095c1c5000104a60de8000824f06fc000411d8386000206bc1b5000102061c2800080e30dec000406b87120002014d2391ee6219431286290c5621544db8a4913da292c52695011856203417e8b7308b641b200bc0e914c600040148015002e0414010811d0e461cdc192807100d62c5c1ce808118e601bc6fa8e4e80e3000400b8015020a00a408e87370d621c8c192802100e21eac06b8080823b005400b8021023a049c094839d00d700040358085215501ae000874f0d620df42ab885f06421eac0358ed28253000400b81270d621d3cb0d811d0052041401080710f56035e2ab80d710c9049e00b8105024e21845c681ff14b9049e0008211023b00040148015002e0414010811d0d621d3cb0d80811cc231cc03881bd01224fb40378e4f0dd20b5a040c0010f2e1ee4078808121fe3de208ec029002e008408e86690242218450e8b8d0205048600080210cd20cac2ab80830242040e081887d29fa296a081ca5b07de0fb451894fd14ba21ec3ec8102824300541cb82351449047600b8021021a21845c694f4821b0b6c9a3410585aa000204cc0010f2e1acc7d487a31d9500c64db8735149500a65318001002a005c01885990bde0b5401080290eb627bc50e83eb173221f431f87c302e21ee4423827f0ca5015e4de873514e500c600b8ec9002a0084088800106a20b5401887970d6601f40738161020a20cc97c8d408063000401886b50d6e4b2470996ab2a5d00c6000875b1e6a586c01780f1010243fca9740298002199c79a8556802f03a4018801500520264696811d002e015c5298d95015343540374017823a00840188099021a2ab40148669002e219401080a90c4a18ac1f0862913da416c86788cb17d60fac5cc890b10fa057c14a401790ca34b40108aad0cd2205c00a806f10ce0454056863701fa1bbc0908017144626fc4fa8a372a3229fc1e883eb173e23740138beb16ae256c4b68fe30b0a40b409884b7041210f200bc09b1a5a0084556801500de19a443380ad024218dc08a80a901fe16cc05a965f20b60684115801713de403c1f583328243335c9d385b91b1d04760488028821b043443282db23cd0436000837d00620264696802905b6041e334801510ca123443380ad14b20004b2f819d0652016c094409981320e7400080290bde42fa05cc62507c218a44db8a490172292a04cc0290062008400a80430132041c6db89c9145a294c4ff910d00de2a145498d950b661a7c0718c7106e1041e02184c910ca005e01080fd0dde19a440b801500de219c9248115015a18dc52c8021155a02a407f905b11ba009c4698987002e27bc1f580cb10fa2d5c4e1829f0fc903fe4f480cb144d03f6432809b247200541cb806f26de3dcc88f85b3202a219c36586c9063618e47e288dd0cee27dc07089f881d7219491c8669002a12344338115015a18dc0758f73144629f453f83d101c103ae04d923910ce3dcc00a839706363f14072ca5d14b603863f090ae8133005402180290062008450e809901c2298a04cc0990001038691c886514b619a400a848d1ee6297443387e1164e02b41e883ef211d00a6014811100520b6c432861f14f6035e010861f01a32884067c62d13e500a601880291a5a008406783e901a22ab4051886510ce4ee47fa80d381964f02068c029019e0fa402c886527723fd49c1869f17c6290a067c001002a00c40148d2d00420b6caa084771de2184430b886710ca18fc0738d95019b54640a391aa81331d5442f83e30131032e04d869f10ca045400a83971b1e405418d802711c23f144b2892507d62e645cf846514d21f7c47640bfa4722a7c02480a317ca09da04cc09900d7106429d4049943626dc5248a47149644c439589611e0201242c34043a92a0002018c0e90062010c00092db0739010e0188077022100c6074803100d6010c05f80c794621cfc52c40bf8002005403792db0cd20814045886710ca02b405bca59016b026c31b8867022a25f42d9965f090e12042dd8fa504f627ac9c38854815b29241ef820c80df039c9e482b28087000400a80310712006c3b080430bde16645d78501095a11a40378d9123d206d411f81cf015a2a146618236815b010c70f80431ee61d8400d85ef0b32140423b8baf095a1b2453e933d0de901be00087610712006c13495bd005e010c07380bf084501ae000801500624b6c3348205131a01d403580ad00020e243ab806e815b026c4338865022a3dcc52c822317fe1b2c18d8be30b664b4c51d8a39030a2ca2035c0e7230a05aa018c205004200a403580770062015c5428a410e7e20ac6ca4031814600c404d8015072e219c04e886507a60f447fa93c107960d6c1f58a690d3e30ac80a92d281470054015807d81ce342a015c01501ce0ed49e483b107ba2d64216887d094e050c3e1802a80ef40a4000406b800200a41c482db00ea298c02c806a80eb00041c48723109a01be66c81f107c6464a035c00110ca3fd489383ca80c700040da8f6a80b300540738e050049)))) (q (q (q (ReplayFast.packedGroup 6 0x1aa003ca63006a00b4003800f009203ac07e4049804621941e58ff5009230045214049805a219c06f83d110ca3dcc1e5804901c20eb201ac02d0046001c2188079002a0e5c52984f31495003e00b9174800f00540118f73005a005c1cb85b1000e2194433811501be0f4400786c90d9600d480a820d08ee0e4c46e88e10cd205141958951012213240d0848b0006057422f400f9ee629f45428a7f267a003c63540df817e288a003c015004600b42188037000e02fe7b98015072e2194433831b202a00ee08a817e80472b2c01d839d002a01bc01180bf14c502e605c8dae817f00ec0168059017d03063cd818a8077219400a803b005a022452d8a1d0c52298c5b4905b02a102ce86785868113039c1da83b121f605b40a1833d047d00ee0168865002a011401b88611b0e022401f8d410076187c52b88b308c61d9c1388d9f1b521e741114089914a1024103403b802a361c00b80e700fa07d40fd82ea806f381c87d81ca805b00ec01680371ace3dcc102808590ca018c9114037805a359c86a803b005a023c6b38205149e292468790db10ca2b44315831b031206140cc8854805b00ec1028085005a3dcc01b8817018201dc044886710ca2b441e983d10c6e06240c2925e806f00b47b98085007608144338865006e045403c863707a202cc04fca6d013e2a12059c085005a00ec4338205006e01e41e888650c6e3dcc072409f8d96092442a402d805a2b2a044d455145900b6042803b040a005440b803721aa01f4016805914c500de00b899b1436294c52480371495021601d8431148601e401d8a4321aa008c56540799ee600541cb88650c7218dc433806b82fe0c6c13a8a7d150a29fc99e964e808b101c683403b808a359c102803b1ee6219452c80638c5618a4365831b031206140c188550bfe245201dc0450076081400a808f00c6296400b9295073e359c432862b0c52005c365831b03122b7c0c289ef133a297c0448a5a80c7023c03880632306106c42e80790d7e0d2422a809f1005011601d8205008a02147b9886510ce0454035901506361b2c0c4818128bd01ae53e806b150902464328867022a16c400b831b04961b2c7b888dd031217dc4a880050992122a042c04500e20212022cacb0076081400b8817143a024494a804514b50246010801502e201c4048821d010e08e469e802f092a145c9744091811606740a1403b810200ec042cf73006a296201dc01504ca02040f4805d047212540e8819d02ae1afc6c3851708ea02144308d671676002c01d84c516be022e67282a5164229ca042c0150102055c0e88017080a24d48119065042e113c2268ce90d1a02ca03bca8114fa2a141488a7e80eb3dcc5428a7f267a0a22035ca23052e29fa02ec19f03ed00de1b98036808b298c01b8a58808733a40aa4021802a005c0378171050e039c132802f0762021c831401781d2005c0488042802f0e7400b401b813626da00bc017003621bc6b38a63008a01dc00d8021143a49144dc8865059218dc31c905b21d6329484387d320062d6c98c404580ee006c02180910cd2008450d89b710ca219c82d8d79257d006e6b380450042005c00a806b03ae017403a87230efe006c0b580770e7208bc03695190c7e043a03ac05d00d6075c1028d6700ee021453180450dde008452c8a1d13de0d6c1f5886510d618dc641886720b621f448b824b11ba01d4198408580860244521407589024a6a02ec045002a01ac0eb8205008602446b38021002e186403a816501160f7420b886710ca045415981e301be21f2022c045148643540108d6700ba01dc0d48a6280bb359c02e80430456020c042810594b6489c53140c19496294c1488a4c810b010c02e822b0106008400b8d6706d2043454b8121286621ec2f785931e910176022839d00b901160218045008617ac04280c1021a008400b82db155a174c23b8211033a1b445408a7d249a27d47c989be8183010c1028091020a061c060810500b9061e08280170042005402e8251027a106c42e8079030e200c22a4251820a010c048801721aa52fa124c1850311043600b810d154106a64f783671439017600b805c821b0414027cca1009d024e86780928183219400b8aa100421894314862b07c2293c4f68a491a1e292c1ad8ad10636152c56f83e70311010e021886480ef005c52f4043a93605dc00a8043010a17342e88499059607540609094808700840868077002a010c6b380850422174487d8ef1027e471c308401781d2005c0d48091031906a652b81a9002d026e04d8248849f026c151424d81360aaa0f3c09b03cd000616380008497026c4be424795220002121cb91000108fe9cd8000847335ac000423798fa000211acc65000108ae2ab8000844b377400042238c0e000210ac6d7000108468a8800084172e2c0004209a6e20002101cb45000107fe65d800083f742a400041f7a686000209cc139000107ce855800083d34b0400041df97260002064c0c9000107768ea800083ab43fc00041d3a06600020e8d1610001073687b800083974a1c00041c78f4600020e2d0a10001070e9838000837f51a400041bd993200020dac33f000106c645f800080e7026c03941ad931200020d3cb17000101fe03f800083471974000419fa87a00020cacb150001062e2e780008313026c96941878a76) (ReplayFast.packedGroup 6 0x6f410182390b8e14542a28475045a184426d81ec806f01c40de90c0806716c40018033006e3bbc531804d800e000c3778a5f14b2005c6dd809b049e26ba01bc0330006001c01b88650c56219c52f8a1d07a2024c53140378d7202040f4826500fe017442c82030472171c28b859d0e2211d2019c01500061ae40038eef006601342378353006e298a026c015002e0e4c0b690fb11224c843ca8519031500de35c8015002e01149578403089218fc6a18e811b6a21fc6bd8be08067000c77780150d72005c019826305664b5c0528261042a0b040df90948067000c7778017002a00dc10280070d7216c43778a63009a296403a84c9028a17dc019847f1a864b5a03ac86707a2219408a80751e02295a03ac5b111ba092c76b8090809b005c94a8a2313d20934514403780fe4aba015c40316b20ec2003c007005601344338865022a00dc31483e10c4a0f445298a4d041e2faa01bc02b002e01348ba886710ca04540038817002a0e5c01b80750cd202b431b802307a22b7c5f58969123a257c03e81e314b2005c03b80791b1e3f24232808c80fb00ac00b804d10ca219c03a8669015a18dc08a8015072e001c01b8023131e298c43388650c6e04540018a5910ce0f445f5895f002e007400a8a5d0d3e363c0658477090227bc837823b097a08c203cc017002a0e5cb2f80770d3e1ddc584818315b501de4d289c3096a28ea03ac04d268d00de0158017009a45d44338865040a001433480ad006e02dc0388106806f00ac00b8003009a45d44328867040a001433480ad0c6e045400384c9023e4a5401b83d11dce01645428a930d3e027a02cc86710ca045431b83d117d6005c4f783eb16ae01644d08a7f0356118202cc0cb14b9001608a83cb08563fd4615869f04f640545f5818912be00140c1823a809b00ac0038015072e01344328867022a01d43148059004726cc5118023144d01d600a80030056001c00b804d00d60e4c52c817514b901ae42f90c12a06077435d8e130a8101360158007009a219c432862b0c52287402cc3d117d6298c1078a5c809b000c3ab85b10056001c00a804d0cd2066c147826310ce2c34432803707a24afc29b8d95019a18fc30886131e32090438d80539c2607bc9d4803e809b0814015804994ba29644328d8f0d3e14dc0484037800e005c94a802b145a03fc511402b806e0e7401b8015000e01f40378865085601640154043905636240514037802a000c35c87eb2cde001c00b80371dde0e4c0608017072600547a781c9028500de003802100061db440b86ef002e08146c4882b252a29640bb8311143a27bc518905b07d648ec43584671226214417d82fd181a04dc0854021802a00840444007802a0e5c2188007006e219443381150086012486a86291492293401189b68093005c003803700860074001886710ca04542188015072e01243349167015a18dc0bf827904f60c0cb2f89a1137e36e451b4049800e00dc02180170006219c4328431002a0e5c04e83cb08563fd41788dbb01a5010e00b800310ce219408a801508620e5c0408a4301b218dc0bf826f2a5e565410e4037800e005401b839d00dd00de00380aa80530ec44149510800f10c400180070052080443388650086219c00a839710ca0454314817f04f629746158a588053000c003800f086200541cb886710ca045401480070006003c00b801d002a00dc02483dd2a22101c02685f7028a11fc23b8342809b1d5491688290b1e12f465e84fb0b8e04c2024c0150006003c01b886510ce0ec41d790fb00be00b4021ca5d028e2962016c0f70eaa48b47e18e5b0976384a014cce50c5207941568a750047038c0bf400f802a005c3ab826505ca01fc08d81392a2222cc02183b0800f005400186b90fd659bc003879b1a7a062c04381f7034a33cc9448ce5088a367c52b4007acde0e9c7a7951103ee021c24840038006359c0168015000e008c7b9813d10ca18940bd800f02da06740cb400f804610c40074023800e000c6b3802d002e008c014898f10ca219c67286290c5618941f08a4f1336292452589b707a2152c6518ca52a622b7c46e8f0909a22ae447a85e7029e01ca014c015002e2cec20595951a7633cc0fb4023800e000c6b3802d0b62008c43288670c5218ac01a819d14b2005c00a839700520f4446e8951164233742648b96806b05b442e823e805326cc512896102fd008e0168007002a000c6b3839708622cec205804519e634ec0fb82e91536021c0df852b00162bcc4328867011618ac13d817e800f000c6b3802d002a023c09e8007033200a2007c02d002e0054001813d1b76219c6b388650c5618a41cb80bf02fe26fc53e89f503b2456a003c003011e00b400a813d1ace219431586291ee6001c029816c800f219c00a8397086205fc18d8a58800700b400a839700463dcc001807710ce219408a831b0d92405456f817f17d6257c0039433285655ac024846507de0fb45848097151d001e4e48a8d152e4e045494003805a001c001800f086202e4432400f801e001a001c00700463dcc0168017002a0e5c2d8803500ea037c43288670d9618a431583d1033a2fac46e81310d92254402d804913922a344d58a9303424c7c71780a12bca000c02680af09150126059820f150d00d60038431001f008c7b98015072e219c43286290c56)) (q (ReplayFast.packedGroup 6 0x1ac40418a5d010b083c82d8298810700bc0438131033a005c4cb89b3143232140e781b10e3a594414085d080ff4354526407180e201f61ce803280e301c4531403ba1b6219c43281af007501c6001800700c216c40c78431006600ac00b8ce500e2297c86d8a5d10ce21943e3899d137228c408a910303cd01c600a818f0e9e3cec024c325005e021c09880f30dc61742019ca630066001c001802b009201c460b80071aea000a038c003002e2b0c6ba807100f319a450e8a5d1c9a005c4ce89ef00ee0fac7f54071943a297452b8e4d002e000c00a9131012a3c0455c80010e9e1ac408e8b1902023c6c43340499aea305c020c0170e9e018c79d83250726055c017403394c6001c024802b006601049a3866914be29744f78c2d1ad244140998cf0808300cc0038003002e010402fc125017901069a38033800e000c0c7802b0b62018405380330cd2297c00b899d14ba26e4518886510ce1f1c4bb81af257d00ce5188a5f14ae297471689b88057298c0018007002a0104015803300f2297c8db874f04161fac038805f1c760264413871a80f32874028d05500a101c60da885f0d621d3c3f58d651c76209c38b40338006001c020802b143a41540198a5f00a3416c04940339dde1d3c01981c3010e07ca015c017158600540288d7500560e4c03a8071010600bc078806a80e3297c50e908720b6295c7db9131199e05640a0402b9aea068c7c380f1279200aa028c6b10e9e082c3cb806f06a20d1a020c00700820e740038041000600540248431002e33940128a5f21b6063c2d88061133a26e451881af03ce18ac432404d832a3e1a020c01500064abc3d08f87009a03c40a94025831e1ac48db874f0f2e1fac02f8e3b255e1e3438d8d45156e148a003c00700a2000ca10800700a2298c001802500820cac0038a5b143a44345b48a5f1f9a05f43e6814916610106003804100a3041452f404194c60104521404d87620ebc0788d3e8083296c0038003004a287400a8b69009a014482a8a5f02fa0102026c04d00e20172026c003002e28ca012c18f0009001e012804d000e298c50e8a5d14b6393488686a5164e1f841f78078804b000c5318025284101ee0369008804b013486a80030f2e00543598fa9004901e655c886510ce18dc78d4077802e0d64036c05b04690136521804d14c601b452d8a5d0fae048a036c00300c6013400380770cd23c2c081806c80ef287452d805d02c601c60388a5680eb04ac0a1407386ca294a038cb6922c6056c898937880db00541cb823d1449018e08e82430f7201660438130809b000c521942100061acc3cb820b000e205c00a9325044a2874026905514b601643348a631e8e433c5b488df11ee01744dc8a31002606ec039806310fa10cc433406380c62da4379887918ce0b0c21b81510c5221a2031c87b10fe1bcc21a8c6680bb005c4ce405986a2454c3e181b914c50136073806f06a2454c1d884191a8100ce00a83510226454c7f989f28047005400b81790161001e001818f0862001c5318015072e134a00dc0bb10c2216410481c50ba1001e001818f2842001600a8045002e072c0a68405126a3afc8118344800703a4001818d0009000e00a800500062ba409e8017000e006c1028393037a457a00dca5900060014574886500ba359a003c0050212000a002c017000e008c00288650066189400d4033802e000c011803310ca001c002801500b201340004059802a012442f801700b2098c035902300c606dc0fc84170699018eac283690c22018c349951f0a72156c27a8f770a4901ae9e480f880c70da40fe405994c60f2c1e281db1fe900ce0028007002e008c01990d5003701ec5298a490036293a019c005002e000c0118007006601641c98865002a018ca4d82b304c24f24307885680c7005400b861308061844aca90610a32057c17f40599dde000a028d1851cd20aca019c0230065012600a801710be05348e94005804608140318865000a021431283de800b005c001802322ea001c031886710ca01341b4805100da08140028669015a298c43280b5099218dc4338115002e4a5402480ff1dce0162031c04d000e008c0318a5f143a4354433905507a2024c5294063802a000c03186b9004621940878d4325ae526c15982612792183c3ca40638d72035c0f5959880a3005c00a807110be05a40b28051204610648fb91a300c63e04096406383e2005442f801700e205a40b2841917ee00fc81186b9018636aca7b85f51e321574253868f022101360038023002a0e5c2188a4321aa00cc4338865022a18dc0bf8279009259ac40d8a80809339cc18d4033802a011443282b32935008e0018015072e16c4019804900c6008c218806b009a21944338a85152618ac314869f063605fa035c85f00d5008e03180490066001c00a839710ca219c315862900460f44531809314bd01ae00b8015029a072c2028b7121f64b52031c0490066001c0018205006e01ac4328c1700da2a4c34f806280d700cc1028049000e00541cb843104ca14ac433886514be18ac0bf91032cd601767398062809300cc0038017009201746dd8a6310ce296400a8a5d0366032c4fd405d802a01ac0014049800600cc00382f3040a00dc02e836914c6005ca6e863f0092184430995850d2a1a4c2f4951e80bb02040f4826500ba) (ReplayFast.packedGroup 6 0x19a45218637143a0f440138ee712f625fc3a6802b152627fc536869f18e2405c0c48f8f0d9d00ae00b89ef07d62e645ab899d0356193a011c01100860012008c00d1486008c86a80810022005c0408015000a007c98b80d920d21ae407383a503ea0ec41da8d3d2c561e0c6d1888d08ea0702011c00503c200349a34011802a005c0a18ffd043900364328011001a00660638002801b187c006800500061c8c00b8015023e006401085e90b3204bc14d8b1b0d7a035c0f587f50a52536c0b38825174201640174021943a033c53d4019801a001408f882b06220342008c865001a005c00a8005006e16c40018011003e03bc433811507a2003c07b80f1003219a475e852b005e0b8406481eb00a500660028015001a008401b800f01ee2c340018723002e0d442fb847f238e03ec2b48d61027e046417082668023003400280030e4600540cd8351001e03dc58680110b9a087409885d109d208a44254011800a00540ee808710b2004409380d7005e384c28a822c8023001400a80f7161a000c3918143005a1c5410f8068801f4f241d88b590c25003600780058006005c00a8005001a359c008830f0e5a1cd4399831705a60c24031811d063204c401195950c364f241868ead196a229c2cc81de802300540068003002e0044027808f027a006400080110006006400b8015001a013c047813d000a1c8c00d823480330034001804f011e1cdc00a80050e46005c59d840b11520ebc00c9595026207540b7819119920b741898ce3238d006600b80151e1633a401d4011801a359c0028003023a004400c8aab006200e200cc00304aa00140c7801908b100460068d67002218942d28005002a063c00b808f027a018c8ba8040804700346b385a5000a005c0319175023a00d2008c015001a00140318017031e047400881312b2a4f241d8841f274247c42c788651ace031475690cc801b0014001800d061e0c2c3968735062e0b4c0c7820b036a0f0c210887c801b0014001800d0046013c555811d006200ac01cc5a50c4a00d657b81308057003401180050006013c0158015023a005c02281308063000c002801714b61cb4032402b8006008c0068aab17ca2f72011c035001a0014001803d0e6e00c466980230c4a00fc01c886907a600aa01cc039000500fe0018723002e005435981c70f2e3cd40b08fa90dce0b9c017812901ea03b40e9803f076210641c94023807a00344328015000600c439b80050c5e015c0378047026207547c080f11c261ee40114047802e0054022d59500d5010603685be8023000c0088a4a807b00f4002811d00061c8c09881cd00b611dc02080450b4a170a022c005036a00d4105800d00e5010601e800d23cd00f6002800d041604740018723002e04c40e695951c9d00e69038a8c806b00340018005031e1cdc0278035007243540184039802a005c28280390f720edc0118e1300d500e60b984f8806b00140068003031e00c45f2805680471ad40b0400d800a000c00680190046095422c804e80470014001872300c61cdc24f85d10037021c0e287b90359006600280030e46005c35981c3010e08d40da804f1c7e1cda006c0050006063c02787371e16015c672801a801302a400a40059c3e000e00280032a160022005d18f022100260748009004600146b38003002e002c11a805b22ea0a72005c0050006006400a4009807a00540028035027a008c00b80411ace000c11a8039010e047422c8045083e10749d091f11d5a002c0068009098659a41da802f094216241238695160650c2005c08700ce06fc0058f78808b00d40118041002a0ebc1228a5f14b640bc52e403d802a001401a813d004600f4020c00300c600e600a8003000a04f400b839300ea359c11a816d010e04a401c8f8111ae015201ccd67075e0ec413380550072002a01ac023000a000c00b80150d66023c0209183046a021c10d81c31f0e00bc095825b00ea0a2c11980348083008c002808f00061acc8c1803d94be00146b38163002e4a5486d8a1d20aa416c02e8beb000627bc52b80770c3e056c2bb8d5a8047000c0c7803d0082008c0258003008200540c7800508160ebc01e8d17008a011c4558526808f0b140024041800600540c7800508160ebc01e8d17008204f4025404188162cec3598859009a0e9c4018883026a346201ec015000a102c1d78b3b0006005c04788a9008256540ea813102de33240c8889d007a0b74a9d91c70d0a09743dc924080830014454808f002a102c1d78b3b1ace000c00b803b022e04d467487b90012002c20982b104ce06fc0b7403b88a654ec1718cfb032204c40438db2806700540c7874f1e7600940244005800a03a2003c01700bd00160038003002e00cc0c780051aea36ea019c003002e263c0da9294800b00541a78017031e050c6dd8405126a381c00290232a720642003c00700f9004e0099055029600ae042807e8027435450d400780e200cc01580170006001c36280610082011c01d905500a226ac4e48a9714820b2487e90db20b6004c109818111ba244409d4051a0aa01440428a8e8077005c00a8397132e26cc50c803b1451010603086b1002e00543a780631e760104192802f10be021c098819d010626ac4e48a41190a073c113871d161a332c57a40838e9e0c9479d802f02020184020885f00c6))) (q (q (ReplayFast.packedGroup 3 0x1400a8025007d004e007800d000a000c391801700c22ecc00d821d002200cc1c94011800a35d4007c00d2492000a006c005001e542c006400f802e00540068ac3031e06d408e813100b60044aca829d001d004608e80050262005c030801f046d00360068443000500360068865023a04c4031949b14864354023400d800a000c00a800d1ace463c088801119ca1b0a008c005001a216c110885903ba07fc2e8821d0262137410c8dc0801b00340088019002600640088005001a20ac6c48017143a290c4ce8cc70012008200cc0190046004400b8005001a45d440b82050dde000c264811f252a219443381152936) (ReplayFast.packedGroup 2 0x3c00c90d5000d006e009800d01ba000a00cc015001e001400880250026000c3918001034e0c9400b81772a5e03c470987b901aa064a000c01b003200540088013001a005c000401b8036004c1ce401b80061c8c0078005064a1ac479a802f0026005c006801d002a001c07885f300510066008800f001a)) (q (ReplayFast.packedGroup 1 0x2c6b34001800e000400d80170022003c561807b0002000c00680db002e004400d800f1586001c00c800900f100660099346800f000400d8013000a) (ReplayFast.packedGroup 0 0xe90002003443780028003004c00280150002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437587 : (runProg 6 (evenMask 217) (s2437587,get4 s2437587 0) p2437587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h43 h54 h58 h59 h60 h61 h64 h89 h94 h105 h107 h110 h122 h125 h188
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437587 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2845,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z949 u67 67),Z4077,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1558,Z2283⟩,⟨⟨Z459,(R (R (R Z3236 u59 59) u64 64) u191 191),Z459,Z459⟩,⟨(R u70 Z1089 70),Z4149,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1701,Z2468⟩,⟨⟨Z633,Z3443,Z633,Z633⟩,(R u57 Z1235 57),Z1851,Z2624⟩,⟨⟨(R u1 Z795 1),Z3818,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1407,(R Z2033 u8 8),Z2733⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z2885 u54 54) u64 64) u184 184),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z984,Z4094,Z984,Z984⟩,Z1578,Z2333⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3292,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u7 Z1130 7),Z1736,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z688 7),Z3521,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R (R Z1317 u89 89) u94 94) u122 122),Z1895,Z2646⟩,⟨⟨Z849,Z4025,Z849,Z849⟩,Z1445,(R Z2062 u72 72),Z2785⟩⟩,⟨⟨⟨Z368,Z2904,Z368,Z368⟩,⟨Z1002,Z4112,Z1002,Z1002⟩,Z1618,Z2384⟩,⟨⟨Z563,Z3318,Z563,Z563⟩,Z1172,(R (R Z1794 u67 67) u107 107),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z727 71),Z3602,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1365,(R u70 Z1947 70),(R u60 Z2662 60)⟩,⟨⟨Z884,Z4042,Z884,Z884⟩,Z1486,(R (R Z2141 u58 58) u170 170),Z2805⟩⟩,⟨⟨⟨Z427,(R (R Z3050 u107 107) u124 124),Z427,Z427⟩,⟨Z1045,(R (R Z4130 u43 43) u107 107),Z1045,Z1045⟩,(R u1 Z1650 1),(R Z2430 u107 107)⟩,⟨⟨Z599,Z3378,Z599,Z599⟩,Z1202,Z1829,Z2583⟩,⟨⟨(R Z763 u8 8),Z3663,(R Z763 u8 8),(R Z763 u8 8)⟩,(R u60 Z1385 60),(R u71 Z1994 71),Z2692⟩,⟨⟨(R Z919 u3 3),Z4059,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1536,(R u60 Z2240 60),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2850,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z957,Z4081,Z957,Z957⟩,Z1563,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R Z468 u66 66),Z3245,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1102 70),Z4154,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1710,Z2478⟩,⟨⟨(R u6 Z642 6),Z3470,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1274,Z1869,Z2629⟩,⟨⟨(R u1 Z804 1),Z3854,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1415,Z2039,Z2742⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2890,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z988,Z4098,Z988,Z988⟩,Z1583,Z2337⟩,⟨⟨Z527,Z3299,Z527,Z527⟩,(R u71 Z1144 71),(R Z1744 u66 66),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z697 7),Z3546,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1321 u94 94) u122 122),(R Z1904 u69 69),Z2650⟩,⟨⟨Z860,Z4030,Z860,Z860⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2074 57),Z2790⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2909,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1019,Z4116,Z1019,Z1019⟩,Z1622,Z2392⟩,⟨⟨Z568,Z3323,Z568,Z568⟩,Z1181,Z1799,(R (R (R Z2562 u54 54) u58 58) u178 178)⟩,⟨⟨Z735,Z3611,Z735,Z735⟩,(R Z1371 u89 89),(R u7 Z1962 7),Z2666⟩,⟨⟨(R Z894 u66 66),Z4047,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1491,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2809⟩⟩,⟨⟨⟨Z434,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z434,Z434⟩,⟨(R Z1054 u69 69),Z4134,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),Z2435⟩,⟨⟨Z609,Z3385,Z609,Z609⟩,(R Z1212 u72 72),Z1836,(R Z2591 u122 122)⟩,⟨⟨Z771,Z3690,Z771,Z771⟩,Z1389,(R u71 Z2002 71),(R Z2698 u124 124)⟩,⟨⟨Z926,Z4064,Z926,Z926⟩,Z1540,Z2260,Z2832⟩⟩⟩,⟨⟨⟨⟨Z141,Z2856,Z141,Z141⟩,⟨(R Z975 u148 148),Z4085,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1567,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z477,Z3255,Z477,Z477⟩,⟨(R u7 Z1116 7),Z4160,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1721,(R Z2483 u110 110)⟩,⟨⟨(R u6 Z650 6),Z3491,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1281,Z1880,Z2637⟩,⟨⟨(R u65 Z824 65),Z4016,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1425 u124 124),Z2045,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2896,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,(R (R Z4103 u43 43) u107 107),Z992,Z992⟩,Z1587,Z2342⟩,⟨⟨(R Z552 u140 140),Z3306,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u71 Z1152 71),Z1752,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z704 7),Z3555,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1914 6),Z2654⟩,⟨⟨(R Z870 u2 2),Z4034,(R Z870 u2 2),(R Z870 u2 2)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),Z2117,Z2794⟩⟩,⟨⟨⟨(R Z391 u137 137),(R u57 Z2927 57),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1028 u5 5),Z4121,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1636 u94 94),Z2410⟩,⟨⟨Z575,Z3352,Z575,Z575⟩,(R Z1189 u8 8),Z1812,(R (R (R Z2567 u54 54) u58 58) u178 178)⟩,⟨⟨Z746,Z3635,Z746,Z746⟩,Z1376,(R u7 Z1973 7),Z2676⟩,⟨⟨Z900,Z4051,Z900,Z900⟩,Z1496,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2813⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1060 6),Z4140,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1682 65),Z2444⟩,⟨⟨Z616,Z3412,Z616,Z616⟩,(R u57 Z1220 57),Z1840,Z2610⟩,⟨⟨Z778,Z3743,Z778,Z778⟩,(R u60 Z1393 60),Z2011,(R (R (R Z2721 u54 54) u61 61) u181 181)⟩,⟨⟨Z933,Z4068,Z933,Z933⟩,Z1545,(R (R Z2270 u107 107) u124 124),Z2836⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z2880 u54 54) u64 64) u184 184),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z979,Z4090,Z979,Z979⟩,Z1572,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z501,(R Z3259 u125 125),Z501,Z501⟩,⟨(R u7 Z1124 7),Z4167,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1727,(R Z2487 u110 110)⟩,⟨⟨(R u70 Z664 70),Z3501,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1293 u58 58) u154 154),Z1886,Z2642⟩,⟨⟨(R u65 Z837 65),Z4020,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1429,Z2054,Z2781⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2900,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,Z4107,Z998,Z998⟩,(R (R Z1609 u64 64) u160 160),Z2348⟩,⟨⟨Z559,(R Z3313 u124 124),Z559,Z559⟩,Z1158,Z1773,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z720 71),Z3586,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1353,(R u70 Z1935 70),(R u60 Z2658 60)⟩,⟨⟨Z876,(R (R Z4038 u43 43) u107 107),Z876,Z876⟩,Z1482,Z2128,Z2801⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1037,(R (R Z4125 u43 43) u107 107),Z1037,Z1037⟩,Z1640,Z2418⟩,⟨⟨Z579,Z3372,Z579,Z579⟩,Z1194,(R Z1825 u164 164),Z2573⟩,⟨⟨Z755,Z3644,Z755,Z755⟩,Z1381,(R u7 Z1978 7),Z2683⟩,⟨⟨Z907,Z4055,Z907,Z907⟩,Z1502,(R u60 Z2235 60),Z2818⟩⟩,⟨⟨⟨Z451,Z3231,Z451,Z451⟩,⟨(R u6 Z1071 6),Z4145,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1695,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z625,Z3424,Z625,Z625⟩,(R u57 Z1229 57),Z1847,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z787 u72 72),Z3756,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1402,Z2022,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z942,Z4072,Z942,Z942⟩,Z1550,Z2276,Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2846,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z950 u67 67),Z4078,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1560,Z2287⟩,⟨⟨Z460,Z3242,Z460,Z460⟩,⟨(R u70 Z1093 70),Z4151,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1704,Z2469⟩,⟨⟨(R u6 Z635 6),Z3445,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1237,Z1852,Z2625⟩,⟨⟨(R u1 Z798 1),Z3823,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1409,(R Z2034 u8 8),Z2736⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2886,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z985,Z4095,Z985,Z985⟩,Z1579,Z2334⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3293,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R Z1132 u151 151),(R Z1741 u66 66),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z691 7),Z3522,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),(R Z1900 u69 69),Z2647⟩,⟨⟨Z854,Z4026,Z854,Z854⟩,(R (R Z1450 u61 61) u157 157),(R Z2063 u72 72),Z2786⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2906,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1003,(R (R Z4113 u43 43) u107 107),Z1003,Z1003⟩,Z1619,Z2385⟩,⟨⟨Z564,Z3319,Z564,Z564⟩,Z1174,(R (R Z1796 u67 67) u107 107),Z2537⟩,⟨⟨(R u71 Z729 71),Z3603,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1366,(R u70 Z1950 70),Z2663⟩,⟨⟨Z886,Z4043,Z886,Z886⟩,Z1487,(R (R Z2142 u58 58) u170 170),Z2806⟩⟩,⟨⟨⟨Z428,Z3158,Z428,Z428⟩,⟨Z1048,(R (R Z4131 u43 43) u107 107),Z1048,Z1048⟩,(R u1 Z1653 1),(R Z2431 u107 107)⟩,⟨⟨(R Z601 u5 5),Z3380,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1204,Z1830,Z2586⟩,⟨⟨Z766,Z3665,Z766,Z766⟩,Z1386,(R u71 Z1997 71),(R Z2694 u124 124)⟩,⟨⟨(R Z921 u3 3),Z4061,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1537,Z2241,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2853,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,Z4082,Z962,Z962⟩,Z1564,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R Z469 u66 66),Z3246,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R Z1105 u94 94),Z4156,(R Z1105 u94 94),(R Z1105 u94 94)⟩,(R Z1715 u2 2),Z2479⟩,⟨⟨(R u6 Z644 6),Z3472,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1275,(R Z1874 u5 5),Z2630⟩,⟨⟨(R u1 Z806 1),Z3866,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1418,Z2040,Z2745⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2891,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z989,Z4100,Z989,Z989⟩,Z1584,Z2339⟩,⟨⟨Z528,Z3300,Z528,Z528⟩,(R u71 Z1146 71),(R Z1745 u66 66),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z700 7),Z3547,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1322,Z1905,Z2651⟩,⟨⟨Z863,Z4031,Z863,Z863⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2081 57),Z2791⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2910,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1022,Z4117,Z1022,Z1022⟩,Z1623,Z2396⟩,⟨⟨Z569,Z3327,Z569,Z569⟩,(R Z1184 u8 8),Z1800,(R (R (R Z2563 u54 54) u58 58) u178 178)⟩,⟨⟨Z739,Z3613,Z739,Z739⟩,(R Z1372 u89 89),(R u7 Z1965 7),(R u60 Z2667 60)⟩,⟨⟨(R Z895 u66 66),Z4048,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1492,(R (R Z2165 u105 105) u110 110),Z2810⟩⟩,⟨⟨⟨Z437,(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190),Z437,Z437⟩,⟨(R Z1055 u69 69),Z4136,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1673 65),Z2437⟩,⟨⟨Z610,Z3386,Z610,Z610⟩,(R Z1213 u72 72),Z1837,(R Z2592 u122 122)⟩,⟨⟨Z772,Z3691,Z772,Z772⟩,(R u60 Z1390 60),(R u71 Z2003 71),(R Z2699 u124 124)⟩,⟨⟨Z928,Z4065,Z928,Z928⟩,Z1541,Z2262,Z2833⟩⟩⟩,⟨⟨⟨⟨Z161,Z2857,Z161,Z161⟩,⟨(R Z976 u148 148),Z4086,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1569,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z480,Z3256,Z480,Z480⟩,⟨(R u7 Z1118 7),Z4161,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1722,(R Z2484 u110 110)⟩,⟨⟨(R u6 Z651 6),Z3495,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1286,Z1881,Z2639⟩,⟨⟨(R u65 Z828 65),Z4017,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1426 u124 124),Z2048,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2897,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z995,Z4104,Z995,Z995⟩,Z1590,Z2343⟩,⟨⟨(R Z553 u140 140),Z3310,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u71 Z1153 71),(R (R Z1768 u3 3) u43 43),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z706 7),Z3557,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1918 6),(R u60 Z2655 60)⟩,⟨⟨Z872,Z4035,Z872,Z872⟩,(R (R Z1478 u94 94) u125 125),Z2122,Z2796⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u57 Z2928 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1032,Z4122,Z1032,Z1032⟩,(R Z1637 u94 94),Z2411⟩,⟨⟨Z576,Z3353,Z576,Z576⟩,Z1190,(R Z1820 u164 164),Z2568⟩,⟨⟨Z749,Z3639,Z749,Z749⟩,Z1378,(R u7 Z1974 7),Z2677⟩,⟨⟨Z902,Z4052,Z902,Z902⟩,Z1497,(R (R Z2169 u110 110) u122 122),Z2814⟩⟩,⟨⟨⟨(R Z446 u2 2),(R (R (R Z3208 u94 94) u110 110) u125 125),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u6 Z1063 6),Z4141,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1685 65),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z618,Z3413,Z618,Z618⟩,(R u57 Z1223 57),Z1841,Z2613⟩,⟨⟨Z781,Z3746,Z781,Z781⟩,(R u60 Z1394 60),Z2016,(R (R (R Z2722 u54 54) u61 61) u181 181)⟩,⟨⟨Z935,Z4069,Z935,Z935⟩,Z1546,(R (R Z2272 u107 107) u124 124),Z2837⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R Z2881 u54 54) u64 64) u184 184),Z187,Z187⟩,⟨Z980,Z4091,Z980,Z980⟩,Z1573,Z2330⟩,⟨⟨Z503,(R Z3260 u125 125),Z503,Z503⟩,(R u7 Z1126 7),Z1730,Z2488⟩,⟨⟨(R u70 Z670 70),Z3505,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1294 u58 58) u154 154),Z1889,Z2643⟩,⟨⟨(R Z840 u89 89),Z4021,(R Z840 u89 89),(R Z840 u89 89)⟩,Z1430,(R Z2059 u72 72),Z2782⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2901,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,Z4108,Z999,Z999⟩,(R (R Z1610 u64 64) u160 160),Z2351⟩,⟨⟨Z560,(R Z3315 u124 124),Z560,Z560⟩,Z1163,Z1775,(R u121 Z2528 121)⟩,⟨⟨(R u71 Z721 71),Z3598,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1354,(R u70 Z1938 70),Z2659⟩,⟨⟨Z878,Z4039,Z878,Z878⟩,Z1483,Z2135,Z2802⟩⟩,⟨⟨⟨Z421,(R u121 Z3036 121),Z421,Z421⟩,⟨Z1039,(R (R Z4126 u43 43) u107 107),Z1039,Z1039⟩,(R u1 Z1644 1),Z2422⟩,⟨⟨Z580,Z3373,Z580,Z580⟩,Z1196,Z1826,Z2577⟩,⟨⟨Z758,Z3645,Z758,Z758⟩,(R u60 Z1382 60),(R u71 Z1988 71),Z2685⟩,⟨⟨Z911,Z4056,Z911,Z911⟩,Z1505,Z2236,Z2819⟩⟩,⟨⟨⟨Z453,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z453,Z453⟩,⟨(R u6 Z1074 6),Z4146,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1696,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z627 u69 69),Z3425,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u57 Z1231 57),Z1848,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z789 u72 72),Z3757,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1403,Z2023,Z2729⟩,⟨⟨(R Z945 u67 67),Z4073,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1552,Z2277,Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2847,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z951,Z4079,Z951,Z951⟩,Z1561,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z463,Z3243,Z463,Z463⟩,⟨(R u70 Z1095 70),Z4152,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1705,Z2470⟩,⟨⟨(R u6 Z638 6),Z3446,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1269,Z1860,Z2627⟩,⟨⟨(R u1 Z800 1),Z3824,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1412,(R Z2035 u8 8),Z2738⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2887,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,Z4096,Z986,Z986⟩,Z1581,Z2335⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3294,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u71 Z1139 71),(R Z1742 u66 66),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z694 7),Z3524,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1319 u89 89) u122 122),(R Z1901 u69 69),Z2648⟩,⟨⟨Z856,Z4027,Z856,Z856⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2070 57),Z2787⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2907,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1004,Z4114,Z1004,Z1004⟩,Z1620,Z2386⟩,⟨⟨Z565,Z3320,Z565,Z565⟩,Z1176,(R (R Z1797 u67 67) u107 107),Z2541⟩,⟨⟨(R u71 Z730 71),Z3608,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1369 u89 89),(R Z1952 u110 110),(R u60 Z2664 60)⟩,⟨⟨Z889,Z4044,Z889,Z889⟩,Z1488,(R (R Z2143 u58 58) u170 170),Z2807⟩⟩,⟨⟨⟨Z431,(R (R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64) u190 190),Z431,Z431⟩,⟨(R Z1051 u69 69),Z4132,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1655 1),(R Z2433 u107 107)⟩,⟨⟨(R Z602 u5 5),Z3382,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1207,Z1832,(R Z2588 u122 122)⟩,⟨⟨Z768,Z3670,Z768,Z768⟩,Z1387,(R u71 Z1999 71),(R Z2695 u124 124)⟩,⟨⟨(R Z924 u3 3),Z4062,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1538,(R u60 Z2242 60),Z2829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z972 u148 148),Z4083,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1565,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R Z472 u66 66),Z3247,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1110,Z4157,Z1110,Z1110⟩,(R Z1716 u2 2),Z2480⟩,⟨⟨(R u6 Z647 6),Z3488,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1277,(R Z1875 u5 5),Z2632⟩,⟨⟨(R Z814 u145 145),Z3868,(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1423 u124 124),Z2042,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2892,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z4101,Z990,Z990⟩,Z1585,Z2340⟩,⟨⟨(R Z550 u140 140),Z3304,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u71 Z1148 71),Z1746,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z701 7),Z3550,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1333,(R u6 Z1909 6),(R u60 Z2652 60)⟩,⟨⟨(R Z866 u2 2),Z4032,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1468,(R u57 Z2083 57),Z2792⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2911,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1025 u5 5),Z4118,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1634 u94 94),Z2398⟩,⟨⟨Z572,Z3328,Z572,Z572⟩,(R Z1186 u8 8),Z1804,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z742,Z3632,Z742,Z742⟩,(R Z1374 u89 89),(R u7 Z1967 7),Z2670⟩,⟨⟨(R Z896 u66 66),Z4049,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1493,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2811⟩⟩,⟨⟨⟨Z440,(R (R (R Z3205 u110 110) u122 122) u125 125),Z440,Z440⟩,⟨(R Z1056 u69 69),Z4138,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1676 65),Z2439⟩,⟨⟨Z612,Z3388,Z612,Z612⟩,(R Z1214 u72 72),Z1838,(R Z2593 u122 122)⟩,⟨⟨Z775,Z3696,Z775,Z775⟩,(R u60 Z1391 60),(R u71 Z2004 71),Z2700⟩,⟨⟨Z929,Z4066,Z929,Z929⟩,Z1543,Z2264,Z2834⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2858,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z977 u148 148),Z4088,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1570,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3257,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,⟨(R u7 Z1120 7),Z4163,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1724,(R Z2485 u110 110)⟩,⟨⟨(R u6 Z653 6),Z3496,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1291 u58 58) u154 154),Z1883,Z2640⟩,⟨⟨(R u65 Z830 65),Z4018,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1427 u124 124),Z2049,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2898,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z996,Z4105,Z996,Z996⟩,Z1595,Z2345⟩,⟨⟨Z554,(R Z3311 u124 124),Z554,Z554⟩,(R u71 Z1155 71),(R (R Z1771 u3 3) u43 43),(R u121 Z2522 121)⟩,⟨⟨(R u71 Z714 71),Z3560,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1920 6),(R u60 Z2656 60)⟩,⟨⟨Z873,Z4036,Z873,Z873⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),Z2124,Z2797⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1034,(R (R Z4123 u43 43) u107 107),Z1034,Z1034⟩,Z1638,Z2412⟩,⟨⟨Z577,Z3357,Z577,Z577⟩,Z1191,(R Z1823 u164 164),Z2570⟩,⟨⟨Z751,Z3641,Z751,Z751⟩,(R u60 Z1379 60),(R u7 Z1976 7),Z2679⟩,⟨⟨Z903,(R (R Z4053 u43 43) u107 107),Z903,Z903⟩,Z1499,Z2223,Z2815⟩⟩,⟨⟨⟨Z448,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125),Z448,Z448⟩,⟨(R u6 Z1065 6),Z4142,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1687 u105 105),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z619,Z3415,Z619,Z619⟩,(R u57 Z1225 57),Z1842,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z784,Z3752,Z784,Z784⟩,(R u60 Z1395 60),Z2017,(R (R (R Z2724 u54 54) u61 61) u181 181)⟩,⟨⟨Z937,Z4070,Z937,Z937⟩,Z1547,(R (R Z2273 u107 107) u124 124),Z2838⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z2883 u54 54) u64 64) u184 184),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z981,(R (R Z4092 u43 43) u107 107),Z981,Z981⟩,Z1575,Z2331⟩,⟨⟨Z506,(R Z3261 u125 125),Z506,Z506⟩,(R u7 Z1127 7),Z1731,(R u57 Z2490 57)⟩,⟨⟨(R (R Z682 u94 94) u110 110),Z3517,(R (R Z682 u94 94) u110 110),(R (R Z682 u94 94) u110 110)⟩,(R (R Z1295 u58 58) u154 154),Z1890,Z2644⟩,⟨⟨Z845,(R (R Z4022 u43 43) u107 107),Z845,Z845⟩,Z1433,(R Z2060 u72 72),Z2783⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2902,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,Z4109,Z1000,Z1000⟩,(R (R Z1612 u64 64) u160 160),Z2354⟩,⟨⟨Z561,(R Z3316 u124 124),Z561,Z561⟩,Z1168,Z1778,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z723 71),Z3599,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1355,(R u70 Z1941 70),Z2660⟩,⟨⟨Z880,Z4040,Z880,Z880⟩,Z1484,(R (R Z2138 u58 58) u170 170),Z2803⟩⟩,⟨⟨⟨Z424,(R u121 Z3038 121),Z424,Z424⟩,⟨Z1041,(R (R Z4127 u43 43) u107 107),Z1041,Z1041⟩,(R u1 Z1647 1),Z2424⟩,⟨⟨Z590,Z3375,Z590,Z590⟩,Z1198,Z1827,Z2579⟩,⟨⟨(R Z760 u8 8),Z3651,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1383,(R u71 Z1991 71),Z2686⟩,⟨⟨Z913,Z4057,Z913,Z913⟩,Z1534,(R u60 Z2237 60),Z2820⟩⟩,⟨⟨⟨Z454,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z454,Z454⟩,⟨(R (R Z1079 u54 54) u150 150),Z4147,(R (R Z1079 u54 54) u150 150),(R (R Z1079 u54 54) u150 150)⟩,Z1698,Z2466⟩,⟨⟨(R Z628 u69 69),Z3427,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u57 Z1232 57),Z1849,Z2621⟩,⟨⟨(R Z790 u72 72),Z3773,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1404,Z2025,Z2730⟩,⟨⟨(R Z947 u67 67),Z4075,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1553,Z2278,Z2843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2849,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z952,(R (R Z4080 u43 43) u107 107),Z952,Z952⟩,Z1562,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z466,Z3244,Z466,Z466⟩,⟨(R u70 Z1099 70),Z4153,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1707,Z2471⟩,⟨⟨(R u6 Z641 6),Z3469,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1272,Z1866,Z2628⟩,⟨⟨(R u1 Z802 1),Z3825,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1413,Z2038,Z2739⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2888,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z987,Z4097,Z987,Z987⟩,Z1582,Z2336⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3298,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u71 Z1142 71),(R Z1743 u66 66),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z695 7),Z3545,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R (R Z1320 u89 89) u94 94) u122 122),(R Z1902 u69 69),(R u60 Z2649 60)⟩,⟨⟨Z858,Z4028,Z858,Z858⟩,(R (R Z1452 u61 61) u157 157),(R u57 Z2072 57),Z2788⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2908,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1013,Z4115,Z1013,Z1013⟩,Z1621,Z2390⟩,⟨⟨Z566,Z3321,Z566,Z566⟩,Z1178,(R (R Z1798 u67 67) u107 107),Z2551⟩,⟨⟨(R u71 Z732 71),Z3610,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1370 u89 89),Z1958,(R u60 Z2665 60)⟩,⟨⟨(R Z892 u66 66),Z4046,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1490,Z2158,Z2808⟩⟩,⟨⟨⟨Z433,(R (R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64) u190 190),Z433,Z433⟩,⟨(R Z1053 u69 69),Z4133,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1661 u161 161),(R Z2434 u107 107)⟩,⟨⟨Z607,Z3384,Z607,Z607⟩,(R Z1210 u72 72),Z1833,(R Z2589 u122 122)⟩,⟨⟨Z769,Z3689,Z769,Z769⟩,(R u60 Z1388 60),(R u71 Z2000 71),(R Z2697 u124 124)⟩,⟨⟨Z925,Z4063,Z925,Z925⟩,Z1539,(R u60 Z2243 60),Z2830⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2855,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z973 u148 148),Z4084,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1566,Z2317⟩,⟨⟨Z474,Z3254,Z474,Z474⟩,⟨(R u7 Z1113 7),Z4158,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1720,(R Z2482 u110 110)⟩,⟨⟨(R u6 Z648 6),Z3489,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1280,Z1879,Z2633⟩,⟨⟨(R u65 Z821 65),Z4015,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1424 u124 124),Z2043,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2895,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z991,Z4102,Z991,Z991⟩,Z1586,Z2341⟩,⟨⟨(R Z551 u140 140),Z3305,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u71 Z1150 71),Z1749,Z2511⟩,⟨⟨(R u7 Z703 7),Z3553,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1339,(R u6 Z1912 6),Z2653⟩,⟨⟨(R Z868 u2 2),Z4033,(R Z868 u2 2),(R Z868 u2 2)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),(R Z2086 u43 43),Z2793⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u57 Z2926 57),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1027 u5 5),Z4119,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1635 u94 94),(R Z2404 u43 43)⟩,⟨⟨Z574,Z3351,Z574,Z574⟩,(R Z1187 u8 8),Z1806,(R (R (R Z2566 u54 54) u58 58) u178 178)⟩,⟨⟨Z745,Z3633,Z745,Z745⟩,Z1375,(R u7 Z1968 7),Z2674⟩,⟨⟨Z898,Z4050,Z898,Z898⟩,Z1494,(R (R Z2167 u105 105) u122 122),Z2812⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1057,Z4139,Z1057,Z1057⟩,(R u65 Z1679 65),Z2440⟩,⟨⟨Z613,Z3390,Z613,Z613⟩,(R Z1215 u72 72),Z1839,Z2594⟩,⟨⟨Z777,Z3703,Z777,Z777⟩,Z1392,Z2005,Z2713⟩,⟨⟨Z931,(R (R Z4067 u43 43) u107 107),Z931,Z931⟩,Z1544,Z2267,Z2835⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2859,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z978,Z4089,Z978,Z978⟩,Z1571,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨(R (R Z500 u3 3) u43 43),(R Z3258 u125 125),(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,⟨(R u7 Z1122 7),Z4164,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1725,Z2486⟩,⟨⟨(R u70 Z661 70),Z3500,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1292 u58 58) u154 154),Z1884,Z2641⟩,⟨⟨(R u65 Z834 65),Z4019,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1428,Z2051,Z2780⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2899,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z997,Z4106,Z997,Z997⟩,Z1601,Z2346⟩,⟨⟨Z557,(R Z3312 u124 124),Z557,Z557⟩,(R u71 Z1156 71),(R (R Z1772 u3 3) u43 43),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z717 71),Z3582,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1923 6),Z2657⟩,⟨⟨Z875,Z4037,Z875,Z875⟩,(R (R Z1480 u89 89) u125 125),Z2126,Z2800⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u121 Z2936 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1035,(R (R Z4124 u43 43) u107 107),Z1035,Z1035⟩,(R Z1639 u94 94),Z2416⟩,⟨⟨Z578,Z3359,Z578,Z578⟩,Z1193,(R Z1824 u164 164),Z2571⟩,⟨⟨Z752,Z3642,Z752,Z752⟩,Z1380,(R u7 Z1977 7),Z2680⟩,⟨⟨Z905,Z4054,Z905,Z905⟩,Z1500,Z2234,Z2817⟩⟩,⟨⟨⟨Z450,Z3211,Z450,Z450⟩,⟨(R u6 Z1069 6),Z4143,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z622,Z3417,Z622,Z622⟩,(R u57 Z1226 57),Z1846,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z786 u72 72),Z3754,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1396,Z2019,(R (R (R Z2725 u54 54) u61 61) u181 181)⟩,⟨⟨Z939,Z4071,Z939,Z939⟩,Z1549,(R (R Z2274 u107 107) u124 124),Z2839⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z2884 u64 64) u184 184),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z982,Z4093,Z982,Z982⟩,Z1576,Z2332⟩,⟨⟨Z512,(R Z3263 u125 125),Z512,Z512⟩,(R u7 Z1129 7),Z1733,(R u57 Z2493 57)⟩,⟨⟨Z686,Z3519,Z686,Z686⟩,Z1309,Z1892,Z2645⟩,⟨⟨Z847,Z4024,Z847,Z847⟩,Z1439,(R Z2061 u72 72),Z2784⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2903,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1001,Z4111,Z1001,Z1001⟩,(R (R Z1613 u64 64) u160 160),Z2382⟩,⟨⟨Z562,Z3317,Z562,Z562⟩,Z1170,Z1784,(R u121 Z2531 121)⟩,⟨⟨(R u71 Z726 71),Z3601,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1358,(R u70 Z1944 70),(R u60 Z2661 60)⟩,⟨⟨Z882,Z4041,Z882,Z882⟩,Z1485,(R (R Z2140 u58 58) u170 170),Z2804⟩⟩,⟨⟨⟨Z425,(R u121 Z3040 121),Z425,Z425⟩,⟨Z1043,(R (R Z4128 u43 43) u107 107),Z1043,Z1043⟩,(R u1 Z1649 1),(R Z2429 u107 107)⟩,⟨⟨Z596,Z3376,Z596,Z596⟩,Z1200,Z1828,Z2580⟩,⟨⟨(R Z761 u8 8),Z3661,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u60 Z1384 60),(R u71 Z1993 71),Z2689⟩,⟨⟨Z916,Z4058,Z916,Z916⟩,Z1535,(R u60 Z2239 60),Z2821⟩⟩,⟨⟨⟨Z457,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z457,Z457⟩,⟨(R u70 Z1086 70),Z4148,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1699,Z2467⟩,⟨⟨(R Z632 u69 69),Z3441,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u57 Z1234 57),Z1850,Z2623⟩,⟨⟨Z792,Z3800,Z792,Z792⟩,Z1406,Z2028,Z2732⟩,⟨⟨(R Z948 u67 67),Z4076,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1555,Z2281,Z2844⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437587 ok2437587)
