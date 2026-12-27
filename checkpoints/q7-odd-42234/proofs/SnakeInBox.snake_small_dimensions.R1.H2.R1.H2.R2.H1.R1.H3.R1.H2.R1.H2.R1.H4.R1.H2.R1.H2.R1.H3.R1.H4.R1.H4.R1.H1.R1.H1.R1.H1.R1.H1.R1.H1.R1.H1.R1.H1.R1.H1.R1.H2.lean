import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507192074449) (lf 286739) (lf 286739)) (node (lf 1035927981531652258) (lf 3178861) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1564735) (lf 104576584825608357357895706)) (node (node (lf 30238650327059) (lf 68727732019293) (lf 30238650327059) (lf 30238650327059)) (node (lf 12684992683) (lf 131952670539816) (lf 12684992683) (lf 12684992683)) (lf 15235326147) (lf 123710025113761)) (node (node (lf 1946378261) (lf 3408153) (lf 1946378261) (lf 1946378261)) (node (lf 1466531) (lf 125359358771296) (lf 1466531) (lf 1466531)) (lf 129206375243971) (lf 128108608643239)) (node (node (lf 1008911880453079196) (lf 3490115) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 101717107875993) (lf 6107603027) (lf 62129722662989))) (node (node (node (lf 1417373) (lf 9445818464106941382832) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 3391859) (lf 128104984289447) (lf 128104984289447)) (lf 105015911309471) (lf 51133398294557)) (node (node (lf 819742003801809042) (lf 141304224751841) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228243495) (lf 105565599039546) (lf 4228243495) (lf 4228243495)) (lf 117111747289283) (lf 7181492323)) (node (node (lf 846764701413228692) (lf 3391779) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12684927125) (lf 138553901154406) (lf 12684927125) (lf 12684927125)) (lf 6241755205) (lf 132506789404901)) (node (node (lf 12013854883) (lf 3211601) (lf 12013854883) (lf 12013854883)) (lf 33539064487979) (lf 1531274456545656852) (lf 139104127639725))) (node (node (node (lf 5570224147) (lf 16577781975) (lf 5570224147) (lf 5570224147)) (node (lf 58827831877675) (lf 3391869) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421873) (lf 53332690034719)) (node (node (lf 101715631349909) (lf 3195139) (lf 101715631349909) (lf 101715631349909)) (node (lf 62125695688745) (lf 125357211287616) (lf 62125695688745) (lf 62125695688745)) (lf 56630151012419) (lf 59930162520133)) (node (node (lf 10671579287) (lf 3522857) (lf 10671579287) (lf 10671579287)) (lf 101717107957927) (lf 6375989319) (lf 61030211084363)) (node (node (lf 15369281699) (lf 3359067) (lf 15369281699) (lf 15369281699)) (lf 855787295844221098) (lf 122610110881943) (lf 62129856929871))) (node (node (node (lf 10268876947) (lf 141303956185305) (lf 10268876947) (lf 10268876947)) (node (lf 1053937981860438178) (lf 126454038577176) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7121298999747529801888) (lf 1008928926708908190)) (node (node (lf 10404368998033204142098) (lf 3293453) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 132503030833321) (lf 1736788) (lf 132503030833321) (lf 132503030833321)) (lf 180325276237892) (lf 130307497435301)) (node (node (lf 53330676293657) (lf 3211577) (lf 53330676293657) (lf 53330676293657)) (lf 66524816023607) (lf 7583965263) (lf 1071986469458690250)) (node (node (lf 10847144907794660253730) (lf 3539297) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 106115557187757) (lf 136903762043033) (lf 1080995317913796782)))) (node (node (node (node (lf 1335443) (lf 141303419347177) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 3211631) (lf 26940786663433) (lf 26940786663433)) (lf 35738356211759) (lf 14899962058)) (node (node (lf 10256777031044749778962) (lf 1711436586065690684) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 15906250925) (lf 102266795671606) (lf 15906250925) (lf 15906250925)) (lf 1017924579749298371) (lf 141302345441441)) (node (node (lf 4093911069) (lf 3522841) (lf 4093911069) (lf 4093911069)) (node (lf 12282388627) (lf 136354475212896) (lf 12282388627) (lf 12282388627)) (lf 129207314800843) (lf 135805324288199)) (node (node (lf 2885984291) (lf 3162439) (lf 2885984291) (lf 2885984291)) (lf 12953526425) (lf 5839151171) (lf 68726792429645))) (node (node (node (lf 647199) (lf 1007667) (lf 647199) (lf 647199)) (node (lf 97318121808009) (lf 3539315) (lf 97318121808009) (lf 97318121808009)) (lf 864796144030826654) (lf 68725987057749)) (node (node (lf 1253401) (lf 141304224555201) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 123157785346106) (lf 11879702695) (lf 11879702695)) (lf 116561924366530) (lf 7181459491)) (node (node (lf 4228128799) (lf 3195173) (lf 4228128799) (lf 4228128799)) (node (lf 103366039732372) (lf 138554169589866) (lf 103366039732372) (lf 103366039732372)) (lf 13758980293) (lf 132506789404841)) (node (node (lf 8338730055520019054755) (lf 3375445) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 94905178124558541550665770) (lf 118761551593620) (lf 139104396091597))) (node (node (node (lf 10403094675) (lf 2039929) (lf 10403094675) (lf 10403094675)) (node (lf 10994736874783114616866) (lf 3506557) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197744825) (lf 52232909938719)) (node (node (lf 119309428072601) (lf 3416479) (lf 119309428072601) (lf 119309428072601)) (node (lf 62126769446957) (lf 136352327729216) (lf 62126769446957) (lf 62126769446957)) (lf 118211393151171) (lf 1603336999258325028)) (node (node (lf 14966579351) (lf 3309867) (lf 14966579351) (lf 14966579351)) (lf 135802102669463) (lf 14027448519) (lf 109412288176133265261609034)) (node (node (lf 15369347237) (lf 3342685) (lf 15369347237) (lf 15369347237)) (lf 855786745484361882) (lf 122609976533143) (lf 61030076833871))) (node (node (node (lf 14295408787) (lf 1153058410315186392) (lf 14295408787) (lf 14295408787)) (node (lf 3288703019) (lf 138548666662936) (lf 3288703019) (lf 3288703019)) (lf 9445602264933327044768) (lf 53332690051153)) (node (node (lf 102814874558611) (lf 3244303) (lf 102814874558611) (lf 102814874558611)) (node (lf 1080961229026328744) (lf 126458199326806) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1663051) (lf 1062975421309026468)) (node (node (lf 88521357631641) (lf 3522875) (lf 88521357631641) (lf 88521357631641)) (lf 35737953443865) (lf 62128917192781) (lf 1071985919098699946)) (node (node (lf 127004935774371) (lf 3457381) (lf 127004935774371) (lf 127004935774371)) (lf 12685107357) (lf 136904298930329) (lf 1974385)))) (node (node (node (node (lf 1122313) (lf 132507057660081) (lf 1122313) (lf 1122313)) (node (lf 10920724715757726105608) (lf 3375473) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11732417495893935505438) (lf 14698496154)) (node (node (lf 118207768879251) (lf 1711436585126035516) (lf 118207768879251) (lf 118207768879251)) (node (lf 8707709976289488486564) (lf 123157516910646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734412128323) (lf 1153045214564843680)) (node (node (lf 6241624093) (lf 3408159) (lf 6241624093) (lf 6241624093)) (node (lf 12416606373) (lf 128658162139236) (lf 12416606373) (lf 12416606373)) (lf 1053962173398221003) (lf 135805726941351)) (node (node (lf 6644097059) (lf 3424585) (lf 6644097059) (lf 6644097059)) (lf 16711622809) (lf 102157552558725185994768402) (lf 132507057873125))) (node (node (node (lf 1695919) (lf 1666398938913718322) (lf 1695919) (lf 1695919)) (node (lf 128105521225897) (lf 3424633) (lf 128105521225897) (lf 128105521225897)) (lf 35738222010417) (lf 68725718556749)) (node (node (lf 18143619751945) (lf 141303419248833) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819226795) (lf 131953878499386) (lf 12819226795) (lf 12819226795)) (lf 125358554316997) (lf 15369789603)) (node (node (lf 4228112407) (lf 3162407) (lf 4228112407) (lf 4228112407)) (node (lf 30239992635415) (lf 1966192) (lf 30239992635415) (lf 30239992635415)) (lf 15906480325) (lf 136904835899561)) (node (node (lf 55528357437477) (lf 3490133) (lf 55528357437477) (lf 55528357437477)) (lf 94905178124557991190806554) (lf 47834326425623) (lf 9298240007368016167116))) (node (node (node (lf 12013756563) (lf 25233924152) (lf 12013756563) (lf 12013756563)) (node (lf 102815948431523) (lf 100065759117336) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171361) (lf 123710025195727)) (node (node (lf 7969822190145161576584) (lf 3547567) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11216124835161333678124) (lf 119860995244116) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 117661570228418) (lf 128108474425541)) (node (node (lf 35736342749213) (lf 3309873) (lf 35736342749213) (lf 35736342749213)) (lf 9076653869361651925158) (lf 14966972619) (lf 131407546245323)) (node (node (lf 56627600613411) (lf 3318163) (lf 56627600613411) (lf 56627600613411)) (lf 68723839311931) (lf 1108007568621101206) (lf 132507192090855))) (node (node (node (lf 14295474325) (lf 1153058409375531192) (lf 14295474325) (lf 14295474325)) (node (lf 4094042157) (lf 105564391079976) (lf 4094042157) (lf 4094042157)) (lf 5033730115) (lf 1585320401457348688)) (node (node (lf 120407194820755) (lf 3178773) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959873587) (lf 138552827412566) (lf 3959873587) (lf 3959873587)) (lf 58829979607107) (lf 56631493189671)) (node (node (lf 123705863954585) (lf 3375425) (lf 123705863954585) (lf 123705863954585)) (lf 11511056563710617518104) (lf 132505178595533) (lf 62129722712141)) (node (node (lf 100617059360931) (lf 3408231) (lf 100617059360931) (lf 100617059360931)) (lf 12953559213) (lf 1117015867454570648) (lf 1657386792662171728)))) (node (node (node (node (lf 1376393) (lf 9445818464107210014928) (lf 1376393) (lf 1376393)) (node (lf 101716168335525) (lf 3482023) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405471) (lf 68725987057755)) (node (node (lf 100615985488019) (lf 17181941948) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228259887) (lf 131953610063926) (lf 4228259887) (lf 4228259887)) (lf 6778626117) (lf 6913040483)) (node (node (lf 12684861595) (lf 3244321) (lf 12684861595) (lf 12684861595)) (node (lf 12013838485) (lf 1867876) (lf 12013838485) (lf 12013838485)) (lf 7315497035) (lf 8781695141208057757862)) (node (node (lf 11476967587) (lf 3162443) (lf 11476967587) (lf 11476967587)) (lf 136901614182553) (lf 51132995510293) (lf 139104127639781))) (node (node (node (lf 1812111379) (lf 16510632114) (lf 1812111379) (lf 1812111379)) (node (lf 8560118005452542083208) (lf 3539321) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208975238779502624) (lf 105181121517887267174711324)) (node (node (lf 10330428900450345582600) (lf 1157563658807279808) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16040583343) (lf 116561118134336) (lf 16040583343) (lf 16040583343)) (lf 5839118407) (lf 15772442819)) (node (node (lf 10805829787) (lf 3408169) (lf 10805829787) (lf 10805829787)) (lf 11437260579666835947542) (lf 6376005711) (lf 1117020816129425576)) (node (node (lf 11342749859) (lf 3424599) (lf 11342749859) (lf 11342749859)) (lf 103916399583387) (lf 1540278906820018198) (lf 9298226494919463764140))) (node (node (node (lf 46731190542357) (lf 141303956299961) (lf 46731190542357) (lf 46731190542357)) (node (lf 129204361715875) (lf 117657945423896) (lf 129204361715875) (lf 129204361715875)) (lf 106115288670369) (lf 122610245099727)) (node (node (lf 50031738724379) (lf 3178765) (lf 50031738724379) (lf 50031738724379)) (node (lf 106114751783081) (lf 128657088397396) (lf 106114751783081) (lf 106114751783081)) (lf 5436399685) (lf 125909316706469)) (node (node (lf 53330676293663) (lf 3424567) (lf 53330676293663) (lf 53330676293663)) (lf 9076653868811560468630) (lf 16040845519) (lf 130307900137643)) (node (node (lf 56628003266595) (lf 3440993) (lf 56628003266595) (lf 56628003266595)) (lf 68723839311901) (lf 136903762043093) (lf 132507192058031))) (node (node (node (lf 47830433718291) (lf 8255266907) (lf 47830433718291) (lf 47830433718291)) (node (lf 7315365933) (lf 123156577386536) (lf 7315365933) (lf 7315365933)) (lf 5570617411) (lf 123710025179345)) (node (node (lf 981871590655615122) (lf 3211543) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3959840787) (lf 128657491050586) (lf 3959840787) (lf 3959840787)) (lf 113813212455107) (lf 1612345298024710182)) (node (node (lf 123708011454621) (lf 3506497) (lf 123708011454621) (lf 123708011454621)) (lf 16711622839) (lf 131955422773452) (lf 59930565189677)) (node (node (lf 819750800968704162) (lf 3539303) (lf 819750800968704162) (lf 819750800968704162)) (lf 139101174472861) (lf 51133398278219) (lf 1657386792527724592))))) (node (node (node (node (node (lf 548883) (lf 132507192074417) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 3309933) (lf 1384489) (lf 1384489)) (lf 35738356244535) (lf 104576584816600607743361050)) (node (node (lf 47832446984211) (lf 68727732019261) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906218155) (lf 136350717116456) (lf 15906218155) (lf 15906218155)) (lf 13624729795) (lf 141302345490593)) (node (node (lf 4093878299) (lf 3424537) (lf 4093878299) (lf 4093878299)) (node (lf 1466515) (lf 126458870415456) (lf 1466515) (lf 1466515)) (lf 129207314784459) (lf 135805726957799)) (node (node (lf 1008911880453079192) (lf 3178821) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 136901614297257) (lf 5704933443) (lf 62129722662957))) (node (node (node (lf 1679517) (lf 9445818463007429755056) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 3424627) (lf 128105521160359) (lf 128105521160359)) (lf 864796144299327662) (lf 68725718605901)) (node (node (lf 963857191877664914) (lf 141304224751809) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 7449468967) (lf 116560715481146) (lf 7449468967) (lf 7449468967)) (lf 125907840311491) (lf 6913024067)) (node (node (lf 1302559) (lf 3457315) (lf 1302559) (lf 1302559)) (node (lf 103366442500260) (lf 1884262) (lf 103366442500260) (lf 103366442500260)) (lf 7315497029) (lf 136904835916005)) (node (node (lf 15235080355) (lf 3342673) (lf 15235080355) (lf 15235080355)) (lf 33539064487963) (lf 119311307415701) (lf 139104396091621))) (node (node (node (lf 3422773267) (lf 16577781943) (lf 3422773267) (lf 3422773267)) (node (lf 58827831894059) (lf 3416479) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421857) (lf 53332690001999)) (node (node (lf 119307817394325) (lf 3219847) (lf 119307817394325) (lf 119307817394325)) (node (lf 62126769446959) (lf 126456722931776) (lf 62126769446959) (lf 62126769446959)) (lf 56630687883331) (lf 59930162274341)) (node (node (lf 12819095707) (lf 3162411) (lf 12819095707) (lf 12819095707)) (lf 135802505339063) (lf 7449731143) (lf 61030211084331)) (node (node (lf 11611218085) (lf 3391835) (lf 11611218085) (lf 11611218085)) (lf 855787295844221082) (lf 135804250415303) (lf 62129856929839))) (node (node (node (lf 117108257235091) (lf 141303956185273) (lf 117108257235091) (lf 117108257235091)) (node (lf 1053944579064430763) (lf 128653061865496) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595545776) (lf 1008928926440472734)) (node (node (lf 87421711769747) (lf 3326221) (lf 87421711769747) (lf 87421711769747)) (node (lf 132504104607917) (lf 119861129461846) (lf 132504104607917) (lf 132504104607917)) (lf 180324605132808) (lf 1062977070778040516)) (node (node (lf 10625612834976808796184) (lf 3359035) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 31339772715033) (lf 62128917192783) (lf 1071986469458690218)) (node (node (lf 10847144912193109418018) (lf 3375461) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 106115557187741) (lf 136904298930389) (lf 1080995317913600174)))) (node (node (node (node (lf 1597587) (lf 132507057856721) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 3285391) (lf 31339370061861) (lf 31339370061861)) (lf 35738356211743) (lf 122060489179290)) (node (node (lf 10256777044239291965458) (lf 1711436586065559612) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12684992677) (lf 105565330604086) (lf 12684992677) (lf 12684992677)) (lf 1613893) (lf 1153045214564909264)) (node (node (lf 6241394717) (lf 3162395) (lf 6241394717) (lf 6241394717)) (node (lf 12550824099) (lf 138553498501216) (lf 12550824099) (lf 12550824099)) (lf 129207314768067) (lf 135805324288167)) (node (node (lf 3422855203) (lf 3227975) (lf 3422855203) (lf 3422855203)) (lf 16711688377) (lf 5839151123) (lf 68726792429613))) (node (node (node (lf 148439304618014) (lf 811091) (lf 148439304618014) (lf 148439304618014)) (node (lf 128104984289445) (lf 3252619) (lf 128104984289445) (lf 128104984289445)) (lf 860289795624386718) (lf 53332555767837)) (node (node (lf 18143619768341) (lf 141303956250849) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243183) (lf 125356808634426) (lf 12819243183) (lf 12819243183)) (lf 125358017388738) (lf 15504023779)) (node (node (lf 6375612447) (lf 3227941) (lf 6375612447) (lf 6375612447)) (node (lf 103366442385556) (lf 1917034) (lf 103366442385556) (lf 103366442385556)) (lf 15906480331) (lf 136904835915945)) (node (node (lf 1351717) (lf 3391829) (lf 1351717) (lf 1351717)) (lf 94905178124558541550665754) (lf 14295793812) (lf 139104396091565))) (node (node (node (lf 12013707411) (lf 3080313) (lf 12013707411) (lf 12013707411)) (node (lf 96218878664867) (lf 3539325) (lf 96218878664867) (lf 96218878664867)) (lf 106115691323553) (lf 12913153249393756454942)) (node (node (lf 6789122479188201341064) (lf 3449251) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62126769446953) (lf 138551351017536) (lf 62126769446953) (lf 62126769446953)) (lf 127007486173379) (lf 13134568224772871192612)) (node (node (lf 14966841503) (lf 3457325) (lf 14966841503) (lf 14966841503)) (lf 105015642742935) (lf 14966989007) (lf 109412288176133265261609002)) (node (node (lf 1026915284316102818) (lf 3162463) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1548349) (lf 135804653068439) (lf 61030076833839))) (node (node (node (lf 10537345173) (lf 1153058410315186360) (lf 10537345173) (lf 10537345173)) (node (lf 3020251173) (lf 1245208) (lf 3020251173) (lf 3020251173)) (lf 9445602263833815416992) (lf 53332690051105)) (node (node (lf 120407060603027) (lf 3260687) (lf 120407060603027) (lf 120407060603027)) (node (lf 1080969475564880044) (lf 128657222615126) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 58829979623499) (lf 1062977070777794724)) (node (node (lf 106113677910173) (lf 3277117) (lf 106113677910173) (lf 106113677910173)) (lf 66524816023593) (lf 7584096337) (lf 1941613)) (node (node (lf 100617059377319) (lf 3506533) (lf 100617059377319) (lf 100617059377319)) (lf 16980091067) (lf 1117015867454570708) (lf 62129856946257)))) (node (node (node (node (lf 2751668233) (lf 141303419314385) (lf 2751668233) (lf 2751668233)) (node (lf 10920724719606218145800) (lf 3408241) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 11732412989545260630046) (lf 122060489179290)) (node (node (lf 100615985504407) (lf 141304224653501) (lf 100615985504407) (lf 100615985504407)) (node (lf 1433647) (lf 125356540198966) (lf 1433647) (lf 1433647)) (lf 55530505150531) (lf 9445746397715736690848)) (node (node (lf 85837127663781805736280084) (lf 3522847) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416606357) (lf 131956697071716) (lf 12416606357) (lf 12416606357)) (lf 1679437) (lf 131407143297191)) (node (node (lf 6644129827) (lf 3457353) (lf 6644129827) (lf 6644129827)) (lf 106115288604825) (lf 1744981) (lf 139104396091627))) (node (node (node (lf 13825851550) (lf 2023651) (lf 13825851550) (lf 13825851550)) (node (lf 6789194545579406164104) (lf 3449251) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738221944865) (lf 68725718556701)) (node (node (lf 10330428900450345598996) (lf 1157563659344281824) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040452267) (lf 136351925076026) (lf 16040452267) (lf 16040452267)) (lf 1630279) (lf 15772475619)) (node (node (lf 6375596055) (lf 3211559) (lf 6375596055) (lf 6375596055)) (node (lf 34638307581975) (lf 138555109113976) (lf 34638307581975) (lf 34638307581975)) (lf 1062963875027697860) (lf 136905372803241)) (node (node (lf 1315075283132653602) (lf 3539285) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 105016045559979) (lf 52232641372183) (lf 9298240007368016167084))) (node (node (node (lf 801725406134829203) (lf 25233924152) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 129204227498147) (lf 102264782405656) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728441) (lf 123710025195679)) (node (node (lf 7969822190145161560200) (lf 3383707) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97318524526761) (lf 123159530176596) (lf 97318524526761) (lf 97318524526761)) (lf 126457663250626) (lf 128108474425509)) (node (node (lf 53328528793629) (lf 3227955) (lf 53328528793629) (lf 53328528793629)) (lf 9076653869361651925142) (lf 16040714443) (lf 131407546245291)) (node (node (lf 30239724216359) (lf 3342687) (lf 30239724216359) (lf 30239724216359)) (lf 68723570860077) (lf 1108004270018969750) (lf 132507192090831))) (node (node (node (lf 954848893111279762) (lf 8389615723) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7315267629) (lf 116559507521576) (lf 7315267629) (lf 7315267629)) (lf 5570601027) (lf 1585320401457348640)) (node (node (lf 120409073901723) (lf 3227925) (lf 120409073901723) (lf 120409073901723)) (node (lf 3691405347) (lf 1753174) (lf 3691405347) (lf 3691405347)) (lf 12175256455500821782594) (lf 61029808136231)) (node (node (lf 123708011454623) (lf 3408193) (lf 123708011454623) (lf 123708011454623)) (lf 12953526455) (lf 132506252353743) (lf 62129722712109)) (node (node (lf 127005338427555) (lf 3424615) (lf 127005338427555) (lf 127005338427555)) (lf 12953559197) (lf 1117015867454554264) (lf 1657386792662171696)))) (node (node (node (node (lf 368669) (lf 9445818464107210014896) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 3506545) (lf 92919941079177) (lf 92919941079177)) (lf 106115691372719) (lf 53332555816989)) (node (node (lf 118208171532435) (lf 16980476092) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449485359) (lf 136351656640566) (lf 7449485359) (lf 7449485359)) (lf 6778691653) (lf 7181475939)) (node (node (lf 10805813397) (lf 3277089) (lf 10805813397) (lf 10805813397)) (node (lf 12685090981) (lf 128658296356966) (lf 12685090981) (lf 12685090981)) (lf 5436448837) (lf 9076843046387410583718)) (node (node (lf 12013838499) (lf 3244363) (lf 12013838499) (lf 12013838499)) (lf 9150449853405433495704) (lf 1531274456545771588) (lf 130307900350669))) (node (node (node (lf 3422724115) (lf 16712130791) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034123400) (lf 3187075) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11806208975238511067168) (lf 1826911)) (node (node (lf 84122774184073) (lf 1157561459784024256) (lf 84122774184073) (lf 84122774184073)) (node (lf 8781505959783715651750) (lf 117660629778496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6912860231) (lf 15772442787)) (node (node (lf 10805829783) (lf 3424553) (lf 10805829783) (lf 10805829783)) (lf 11437233557518980268054) (lf 7449747535) (lf 1117024664621465768)) (node (node (lf 125905424130211) (lf 3473751) (lf 125905424130211) (lf 125905424130211)) (lf 105015911276699) (lf 1540282755446259734) (lf 9298240007367613317292))) (node (node (node (lf 1243008891927830546) (lf 136905775456473) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 129205167055019) (lf 119856968712216) (lf 129205167055019) (lf 129205167055019)) (lf 141300197695665) (lf 122610245099679)) (node (node (lf 50031738740763) (lf 3195149) (lf 50031738740763) (lf 50031738740763)) (node (lf 132503030849705) (lf 131955623329876) (lf 132503030849705) (lf 132503030849705)) (lf 4765294601) (lf 130307766132933)) (node (node (lf 35736342732825) (lf 3473719) (lf 35736342732825) (lf 35736342732825)) (lf 1515577) (lf 8781650092566125297862) (lf 131407411962059)) (node (node (lf 56628540137507) (lf 3473761) (lf 56628540137507) (lf 56628540137507)) (lf 11658630518499585654812) (lf 119311441764505) (lf 131407411994831))) (node (node (node (lf 30238650343447) (lf 8255266875) (lf 30238650343447) (lf 30238650343447)) (node (lf 90673421238059478307651620) (lf 125355600674856) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 97322144410151951708749891) (lf 141302345490649)) (node (node (lf 981886983952629915) (lf 3227927) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11289668611578869858322) (lf 136354072559706) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 120410416455883) (lf 1612349146650951718)) (node (node (lf 123708011454617) (lf 3522881) (lf 123708011454617) (lf 123708011454617)) (lf 106115288719529) (lf 131956429430990) (lf 68726792478797)) (node (node (lf 1035923583082487970) (lf 3359083) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 16980091053) (lf 51133398278171) (lf 141303419363565))))) (node (node (node (node (node (lf 548899) (lf 141303419363505) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 3342701) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244527) (lf 104576584825607806998102042)) (node (node (lf 47832447049751) (lf 68726792364093) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686309) (lf 138549740404776) (lf 11879686309) (lf 11879686309)) (lf 15235342531) (lf 141302345441489)) (node (node (lf 6241361947) (lf 3473689) (lf 6241361947) (lf 6241361947)) (node (lf 12550856883) (lf 128657893703776) (lf 12550856883) (lf 12550856883)) (lf 120410416439491) (lf 131407277777095)) (node (node (lf 1335331) (lf 3195205) (lf 1335331) (lf 1335331)) (lf 136901614297241) (lf 5704933395) (lf 68727060930637))) (node (node (node (lf 1679533) (lf 1007715) (lf 1679533) (lf 1679533)) (node (lf 128104447402121) (lf 3473779) (lf 128104447402121) (lf 128104447402121)) (lf 864796144299327646) (lf 68725718605853)) (node (node (lf 963870386419859607) (lf 141304224686305) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 7449600047) (lf 117660227125306) (lf 7449600047) (lf 7449600047)) (lf 125908377182403) (lf 6913024035)) (node (node (lf 2214846491) (lf 3522851) (lf 2214846491) (lf 2214846491)) (node (lf 103366442500244) (lf 131957099724906) (lf 103366442500244) (lf 103366442500244)) (lf 7315628109) (lf 128108608659625)) (node (node (lf 12013887651) (lf 3162451) (lf 12013887651) (lf 12013887651)) (lf 34638576050203) (lf 14497259716) (lf 132507057823949))) (node (node (node (lf 5570256915) (lf 16577650871) (lf 5570256915) (lf 5570256915)) (node (lf 58827831861283) (lf 3441021) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744829) (lf 53332690001951)) (node (node (lf 119307280490633) (lf 3227907) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737416605737) (lf 128655746220096) (lf 35737416605737) (lf 35737416605737)) (lf 56630687948871) (lf 1603340847750594628)) (node (node (lf 14966579355) (lf 3244331) (lf 14966579355) (lf 14966579355)) (lf 101717107859607) (lf 7449862223) (lf 59930565173323)) (node (node (lf 125905692598437) (lf 3178845) (lf 125905692598437) (lf 125905692598437)) (lf 855787295844155546) (lf 119311441649815) (lf 62129856897103))) (node (node (node (lf 10537312403) (lf 141303956054201) (lf 10537312403) (lf 10537312403)) (node (lf 1053944578930204834) (lf 131951596797976) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595545760) (lf 1004422578034032798)) (node (node (lf 102815008792731) (lf 3162383) (lf 102815008792731) (lf 102815008792731)) (node (lf 132504104607913) (lf 123159664394326) (lf 132504104607913) (lf 132504104607913)) (lf 180325276237832) (lf 1062977070778040484)) (node (node (lf 10625756950164884652056) (lf 3391803) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 66524279136297) (lf 6510223437) (lf 1071986469458493610)) (node (node (lf 96218610196643) (lf 3391845) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472891) (lf 123709622493337) (lf 1080995317645164718)))) (node (node (node (node (lf 1597603) (lf 141303419347153) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 3309935) (lf 26940786647049) (lf 26940786647049)) (lf 34638576148527) (lf 14899962010)) (node (node (lf 87421443301523) (lf 14020088513050138345532) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906218149) (lf 116560447045686) (lf 15906218149) (lf 15906218149)) (lf 5704818755) (lf 1013431976446263456)) (node (node (lf 4093878293) (lf 3277083) (lf 4093878293) (lf 4093878293)) (node (lf 12550824083) (lf 1835104) (lf 12550824083) (lf 12550824083)) (lf 981897982156300482) (lf 128108608413863)) (node (node (lf 2886000675) (lf 3375433) (lf 2886000675) (lf 2886000675)) (lf 12416524441) (lf 6107586627) (lf 110016382146554406048989228))) (node (node (node (lf 1433759) (lf 811059) (lf 1433759) (lf 1433759)) (node (lf 128105521160357) (lf 3375481) (lf 128105521160357) (lf 128105521160357)) (lf 1581121) (lf 68725987057741)) (node (node (lf 13745439023113) (lf 141303956250817) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040468655) (lf 126456320278586) (lf 16040468655) (lf 16040468655)) (lf 125358554259650) (lf 15772459235)) (node (node (lf 2080595991) (lf 3309861) (lf 2080595991) (lf 2080595991)) (node (lf 1499191) (lf 136355548954736) (lf 1499191) (lf 1499191)) (lf 14027432133) (lf 136905372803301)) (node (node (lf 24741763391523) (lf 3424597) (lf 24741763391523) (lf 24741763391523)) (lf 94905178124558541550600218) (lf 118761551593620) (lf 139104127590605))) (node (node (node (lf 10403111059) (lf 25233924152) (lf 10403111059) (lf 10403111059)) (node (lf 102816082665643) (lf 3383707) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744817) (lf 12913148743045081579550)) (node (node (lf 7969822190145161576596) (lf 3482023) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11215908654132681343016) (lf 1572928) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 127008023044291) (lf 1603340847750348836)) (node (node (lf 8191210140627843104918) (lf 3178801) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 135802505322663) (lf 16040730831) (lf 109412288167125515646877738)) (node (node (lf 1368103) (lf 3244383) (lf 1368103) (lf 1368103)) (lf 35738222026797) (lf 1108007568621101254) (lf 13503521126143666798638))) (node (node (node (lf 117108525703317) (lf 1153058410315055288) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315234859) (lf 100066832859176) (lf 7315234859) (lf 7315234859)) (lf 1597507) (lf 53332689952801)) (node (node (lf 120409073885339) (lf 3293455) (lf 120409073885339) (lf 120409073885339)) (node (lf 1080969475564863656) (lf 131955757547606) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 50033081278531) (lf 1892455)) (node (node (lf 123705863954589) (lf 3277119) (lf 123705863954589) (lf 123705863954589)) (lf 66524816023577) (lf 12396716473473078771788) (lf 62129722712165)) (node (node (lf 127005338443943) (lf 3539301) (lf 127005338443943) (lf 127005338443943)) (lf 139100906021037) (lf 1008925627905638552) (lf 62129856946225)))) (node (node (node (node (lf 145138219417609) (lf 141303419314353) (lf 145138219417609) (lf 145138219417609)) (node (lf 10920724719606218129416) (lf 3441009) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691405495) (lf 53332555817045)) (node (node (lf 118208171548823) (lf 17181941996) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288719403) (lf 126456051843126) (lf 3288719403) (lf 3288719403)) (lf 55531042021443) (lf 1153045214162190496)) (node (node (lf 10805813403) (lf 3178785) (lf 10805813403) (lf 10805813403)) (node (lf 12685041829) (lf 136354743648356) (lf 12685041829) (lf 12685041829)) (lf 5436448843) (lf 9076870068535266394310)) (node (node (lf 87650737709102135901454371) (lf 3490121) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 136902151184553) (lf 51132995625029) (lf 132507057873101))) (node (node (node (lf 1204243) (lf 2023603) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123428) (lf 3473785) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806208975238779568176) (lf 105180088500219139439820828)) (node (node (lf 10330428896601853558792) (lf 1157563659344281792) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12819226791) (lf 138550948364346) (lf 12819226791) (lf 12819226791)) (lf 5839052867) (lf 15504007363)) (node (node (lf 6375858207) (lf 3227943) (lf 6375858207) (lf 6375858207)) (node (lf 93694038668630720082395158) (lf 2031736) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1695823) (lf 1117024664621465828)) (node (node (lf 1315106069726666786) (lf 3359063) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 105016045559963) (lf 1540282755446358086) (lf 8855504637150434525356))) (node (node (node (lf 1220629) (lf 141303956300009) (lf 1220629) (lf 1220629)) (node (lf 129205167038635) (lf 105563317338136) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728433) (lf 123710025162959)) (node (node (lf 1269787) (lf 3178761) (lf 1269787) (lf 1269787)) (node (lf 106114751783085) (lf 125358553464916) (lf 106114751783085) (lf 106114751783085)) (lf 126458200121538) (lf 130307497681093)) (node (node (lf 35736342749209) (lf 3359031) (lf 35736342749209) (lf 35736342749209)) (lf 9076626847213796245654) (lf 14966972615) (lf 130307900334283)) (node (node (lf 56628003282983) (lf 3375457) (lf 56628003282983) (lf 56628003282983)) (lf 68723570860061) (lf 1108007568553853078) (lf 132507192090799))) (node (node (node (lf 1237015) (lf 8389615707) (lf 1237015) (lf 1237015)) (node (lf 4094009381) (lf 117659019165736) (lf 4094009381) (lf 4094009381)) (lf 6644342851) (lf 1585320401457250336)) (node (node (lf 120409073868947) (lf 3277077) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691405331) (lf 123159932829786) (lf 3691405331) (lf 3691405331)) (lf 12175328513094859710530) (lf 1612349146651181126)) (node (node (lf 106113677893785) (lf 3440961) (lf 106113677893785) (lf 106113677893785)) (lf 12416639145) (lf 132506252353741) (lf 68726792478821)) (node (node (lf 127005875298467) (lf 3457383) (lf 127005875298467) (lf 127005875298467)) (lf 16980123837) (lf 1794139) (lf 13577312605488510795824)))) (node (node (node (node (lf 630829) (lf 8892402629997261095088) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 3539313) (lf 128104447402149) (lf 128104447402149)) (lf 106115691372703) (lf 51133398294605)) (node (node (lf 118209782145171) (lf 140754468831420) (lf 118209782145171) (lf 118209782145171)) (node (lf 3154468903) (lf 138550679928886) (lf 3154468903) (lf 3154468903)) (lf 55531042086981) (lf 6778806339)) (node (node (lf 12684894365) (lf 3326241) (lf 12684894365) (lf 12684894365)) (node (lf 12685090965) (lf 131956831289446) (lf 12685090965) (lf 12685090965)) (lf 6241787981) (lf 9076870068535266164902)) (node (node (lf 15235063971) (lf 3342667) (lf 15235063971) (lf 15235063971)) (lf 1531963) (lf 1531274456545771540) (lf 130307900350637))) (node (node (node (lf 1812127763) (lf 16712130775) (lf 1812127763) (lf 1812127763)) (node (lf 8560118009301034107016) (lf 3219847) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208974138999439392) (lf 53332690034775)) (node (node (lf 119307280507029) (lf 3162371) (lf 119307280507029) (lf 119307280507029)) (node (lf 1450033) (lf 119859653066816) (lf 1450033) (lf 1450033)) (lf 6912925767) (lf 8634112179769926238370)) (node (node (lf 12819112095) (lf 3457321) (lf 12819112095) (lf 12819112095)) (lf 11437260579666835849238) (lf 5302214727) (lf 1117024664621449384)) (node (node (lf 11611185315) (lf 3490135) (lf 11611185315) (lf 11611185315)) (lf 105015911211163) (lf 122610110881991) (lf 1957999))) (node (node (node (lf 1243039678521843730) (lf 136905775456441) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 129205167022243) (lf 123155503644696) (lf 129205167022243) (lf 129205167022243)) (lf 141300197695649) (lf 1008928926708973774)) (node (node (lf 50031738707987) (lf 3244301) (lf 50031738707987) (lf 50031738707987)) (node (lf 132504104607919) (lf 136353669906516) (lf 132504104607919) (lf 132504104607919)) (lf 5436399625) (lf 130307766132901)) (node (node (lf 53328528777241) (lf 3506487) (lf 53328528777241) (lf 53328528777241)) (lf 35737953558569) (lf 1712209) (lf 131407411765419)) (node (node (lf 56628540203047) (lf 3490145) (lf 56628540203047) (lf 56628540203047)) (lf 11658900734477227884572) (lf 136904298930391) (lf 131407411994799))) (node (node (node (lf 47830836387863) (lf 8255135803) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879686315) (lf 126455112319016) (lf 11879686315) (lf 11879686315)) (lf 13356277955) (lf 123710025179297)) (node (node (lf 981886983952621714) (lf 3277079) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1499315) (lf 138553095848026) (lf 1499315) (lf 1499315)) (lf 129206509478091) (lf 13208364209366475784230)) (node (node (lf 864779649745649816) (lf 3547567) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115288719513) (lf 131956429430988) (lf 68726792478765)) (node (node (lf 1035927981128999074) (lf 3391851) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 16980091037) (lf 104576584825608357357961290) (lf 132507192107217))))) (node (node (node (node (node (lf 141841429446674) (lf 132507191877809) (lf 141841429446674) (lf 141841429446674)) (node (lf 22542605918217) (lf 3162479) (lf 22542605918217) (lf 22542605918217)) (lf 35738356244511) (lf 122610245001371)) (node (node (lf 10256632915856673923090) (lf 1711436586065690716) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12685025453) (lf 1376296) (lf 12685025453) (lf 12685025453)) (lf 15235375299) (lf 123709622460577)) (node (node (lf 2214830101) (lf 3490073) (lf 2214830101) (lf 2214830101)) (node (lf 12282388643) (lf 131956428636256) (lf 12282388643) (lf 12282388643)) (lf 129206509461699) (lf 131407277777063)) (node (node (lf 2617548835) (lf 3227973) (lf 2617548835) (lf 2617548835)) (lf 12953526441) (lf 6107619411) (lf 68727060930605))) (node (node (node (lf 13691617436) (lf 1007699) (lf 13691617436) (lf 13691617436)) (node (lf 101716705222821) (lf 3506547) (lf 101716705222821) (lf 101716705222821)) (lf 864796144299262110) (lf 53332555767885)) (node (node (lf 963870386419851410) (lf 141304224686273) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11879702699) (lf 119859250413626) (lf 11879702699) (lf 11879702699)) (lf 125908377247941) (lf 7181459523)) (node (node (lf 2214846487) (lf 3178789) (lf 2214846487) (lf 2214846487)) (node (lf 101167016476820) (lf 136355146301546) (lf 101167016476820) (lf 101167016476820)) (lf 14027432139) (lf 136905372803303)) (node (node (lf 15235113123) (lf 3277139) (lf 15235113123) (lf 15235113123)) (lf 94902964506261946789871642) (lf 14497259668) (lf 132507057823917))) (node (node (node (lf 10134659219) (lf 1117028512710705334) (lf 10134659219) (lf 10134659219)) (node (lf 10994520702001000833058) (lf 3473789) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691389105) (lf 52232909938767)) (node (node (lf 119309428007061) (lf 3350935) (lf 119309428007061) (lf 119309428007061)) (node (lf 62125695672361) (lf 131954281152576) (lf 62125695672361) (lf 62125695672361)) (lf 12027736550504854511682) (lf 1603340847750594596)) (node (node (lf 12819095703) (lf 3260715) (lf 12819095703) (lf 12819095703)) (lf 135802102669479) (lf 14027448523) (lf 59930565173291)) (node (node (lf 15369314469) (lf 3277149) (lf 15369314469) (lf 15369314469)) (lf 846779546229620890) (lf 135804653068487) (lf 62129856897071))) (node (node (node (lf 117108525670547) (lf 136904835801273) (lf 117108525670547) (lf 117108525670547)) (node (lf 1417261) (lf 136349643374616) (lf 1417261) (lf 1417261)) (lf 9445602264933595480224) (lf 1843297)) (node (node (lf 120407194837147) (lf 3211535) (lf 120407194837147) (lf 120407194837147)) (node (lf 864788446912544936) (lf 125358687682646) (lf 864788446912544936) (lf 864788446912544936)) (lf 180325276221448) (lf 1044961022799544484)) (node (node (lf 10625756967207516225564) (lf 3440955) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 66524279136281) (lf 7583965261) (lf 1062978719843958954)) (node (node (lf 100616656707747) (lf 3424613) (lf 100616656707747) (lf 100616656707747)) (lf 12685107373) (lf 136903762026649) (lf 1076488969238724782)))) (node (node (node (node (lf 13020446866) (lf 141303419347121) (lf 13020446866) (lf 13020446866)) (node (lf 10920724719606218145828) (lf 3342703) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 34638576148511) (lf 122060489179290)) (node (node (lf 100615582834835) (lf 14020088513050138345532) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906349229) (lf 117659958689846) (lf 15906349229) (lf 15906349229)) (lf 6778560579) (lf 1153045214564909216)) (node (node (lf 6241361941) (lf 3440925) (lf 6241361941) (lf 6241361941)) (node (lf 12685090995) (lf 126459138850916) (lf 12685090995) (lf 12685090995)) (lf 1053955576194228418) (lf 135805726941383)) (node (node (lf 3422871587) (lf 3408201) (lf 3422871587) (lf 3422871587)) (lf 16711622825) (lf 6107586579) (lf 110016824881924623630434348))) (node (node (node (lf 1695903) (lf 679987) (lf 1695903) (lf 1695903)) (node (lf 128104447385737) (lf 3408249) (lf 128104447385737) (lf 128104447385737)) (lf 35738356162593) (lf 68725987057693)) (node (node (lf 31337759301641) (lf 141303956119745) (lf 31337759301641) (lf 31337759301641)) (node (lf 11745452199) (lf 128655343566906) (lf 11745452199) (lf 11745452199)) (lf 1026937276964839618) (lf 15369789635)) (node (node (lf 6375596059) (lf 3326245) (lf 6375596059) (lf 6375596059)) (node (lf 31339772698647) (lf 138554572243056) (lf 31339772698647) (lf 31339772698647)) (lf 15906513101) (lf 132506789388457)) (node (node (lf 55528088969251) (lf 3473749) (lf 55528088969251) (lf 55528088969251)) (lf 94905178115550791936065562) (lf 1761367) (lf 139104127590573))) (node (node (node (lf 12013723795) (lf 25233924152) (lf 12013723795) (lf 12013723795)) (node (lf 129204361732267) (lf 92369177608216) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744801) (lf 123710025195735)) (node (node (lf 7969822186296669536392) (lf 3514795) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11216124826914795126824) (lf 117661971955796) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 127008023109831) (lf 130307766132963)) (node (node (lf 1318945) (lf 3211569) (lf 1318945) (lf 1318945)) (lf 7010591510958326464662) (lf 13893198023) (lf 109412288176132714901618730)) (node (node (lf 30239321546787) (lf 3277151) (lf 30239321546787) (lf 30239321546787)) (lf 35738222026781) (lf 999917878962077846) (lf 13503516619794991923246))) (node (node (node (lf 14295441557) (lf 1121531562716496056) (lf 14295441557) (lf 14295441557)) (node (lf 3288703013) (lf 102265856147496) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 53332555735073)) (node (node (lf 102815008776339) (lf 3326223) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466419) (lf 136353804124246) (lf 1466419) (lf 1466419)) (lf 58829979639883) (lf 61029808365639)) (node (node (lf 106113677910169) (lf 3350935) (lf 106113677910169) (lf 106113677910169)) (lf 66524279021593) (lf 123709085573325) (lf 68727060930667)) (node (node (lf 127005875314855) (lf 3359079) (lf 127005875314855) (lf 127005875314855)) (lf 139100906021021) (lf 1117012018962530456) (lf 62129722499121)))) (node (node (node (node (lf 1245321) (lf 141303419117745) (lf 1245321) (lf 1245321)) (node (lf 97318121824421) (lf 3457393) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405487) (lf 53332555817037)) (node (node (lf 118209782161559) (lf 140754468831420) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288719399) (lf 128655075131446) (lf 3288719399) (lf 3288719399)) (lf 5704884293) (lf 1859683)) (node (node (lf 10537361557) (lf 3211553) (lf 10537361557) (lf 10537361557)) (node (lf 12685041813) (lf 138553766936676) (lf 12685041813) (lf 12685041813)) (lf 6241755211) (lf 9076870068535266394278)) (node (node (lf 11208532131) (lf 3539273) (lf 11208532131) (lf 11208532131)) (lf 136902151184537) (lf 46734814781461) (lf 132507057873069))) (node (node (node (lf 1543675923) (lf 1859763) (lf 1543675923) (lf 1543675923)) (node (lf 8560081976655523119240) (lf 3506553) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238779568160) (lf 105181121531399715726917660)) (node (node (lf 10330428900450345598984) (lf 1157563659344150720) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16040452263) (lf 1523770) (lf 16040452263) (lf 16040452263)) (lf 6912794691) (lf 15504007331)) (node (node (lf 86441664369572614550798358) (lf 3375401) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11437260579666835947558) (lf 2064508) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436465223) (lf 1080992019110461608)) (node (node (lf 95119098552483) (lf 3408215) (lf 95119098552483) (lf 95119098552483)) (lf 103916399648923) (lf 1540282755446358038) (lf 9298240007368015970476))) (node (node (node (lf 46730922074131) (lf 141303956299993) (lf 46730922074131) (lf 46730922074131)) (node (lf 102816082649251) (lf 116558433779736) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728417) (lf 123710025162911)) (node (node (lf 50029859676187) (lf 3227913) (lf 50029859676187) (lf 50029859676187)) (node (lf 132503030849709) (lf 126458065109076) (lf 132503030849709) (lf 132503030849709)) (lf 126458200178887) (lf 130307497681061)) (node (node (lf 53328528793625) (lf 3408183) (lf 53328528793625) (lf 53328528793625)) (lf 9076653869361651826838) (lf 16040714439) (lf 130307900334251)) (node (node (lf 56628540153895) (lf 3408225) (lf 56628540153895) (lf 56628540153895)) (lf 68723839311917) (lf 123709622509781) (lf 132507192058063))) (node (node (node (lf 30238247673875) (lf 8389615675) (lf 30238247673875) (lf 30238247673875)) (node (lf 7315234853) (lf 119858042454056) (lf 7315234853) (lf 7315234853)) (lf 5033746499) (lf 1585320401323032608)) (node (node (lf 837756402579759250) (lf 3162391) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3959840803) (lf 125358956118106) (lf 3959840803) (lf 3959840803)) (lf 12175328519692063703115) (lf 1612349146651181094)) (node (node (lf 123705863938201) (lf 3473729) (lf 123705863938201) (lf 123705863938201)) (lf 12416639129) (lf 123159329751244) (lf 59930565189709)) (node (node (lf 127005875364007) (lf 3506535) (lf 127005875364007) (lf 127005875364007)) (lf 139101174472877) (lf 52233044189259) (lf 1657386792661942320)))) (node (node (node (node (lf 147339658756124) (lf 9445818464107209818288) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716705222823) (lf 3359091) (lf 101716705222823) (lf 101716705222823)) (lf 105015911309487) (lf 68725718605909)) (node (node (lf 118209782210711) (lf 141304224751857) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243499) (lf 1490998) (lf 4228243499) (lf 4228243499)) (lf 11953940565911115702338) (lf 6778806307)) (node (node (lf 12684861589) (lf 3359011) (lf 12684861589) (lf 12684861589)) (node (lf 12416491669) (lf 136354877866086) (lf 12416491669) (lf 12416491669)) (lf 7315529805) (lf 9076870067985174806694)) (node (node (lf 11476983971) (lf 3178833) (lf 11476983971) (lf 11476983971)) (lf 34638710399027) (lf 1531270608053633044) (lf 139104127639757))) (node (node (node (lf 3422740499) (lf 16712130743) (lf 3422740499) (lf 3422740499)) (node (lf 1400875) (lf 3375485) (lf 1400875) (lf 1400875)) (lf 106115691421881) (lf 53332690034767)) (node (node (lf 88520954912905) (lf 3187075) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737416622121) (lf 123158187999296) (lf 35737416622121) (lf 35737416622121)) (lf 47834057990211) (lf 1876069)) (node (node (lf 14966595743) (lf 3506473) (lf 14966595743) (lf 14966595743)) (lf 11437260579116744491030) (lf 6375989323) (lf 1925227)) (node (node (lf 125905692565667) (lf 3539287) (lf 125905692565667) (lf 125905692565667)) (lf 102816351084699) (lf 135804653084887) (lf 62129856929895))) (node (node (node (lf 86321931657363) (lf 136905775325369) (lf 86321931657363) (lf 86321931657363)) (node (lf 837765199746654370) (lf 125354526933016) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197630113) (lf 1008928926708973726)) (node (node (lf 10404224882845128286226) (lf 3260685) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106114751766697) (lf 138552693194836) (lf 106114751766697) (lf 106114751766697)) (lf 5436383241) (lf 128108474179749)) (node (node (lf 53330676293661) (lf 3522871) (lf 53330676293661) (lf 53330676293661)) (lf 35737953558553) (lf 6510223439) (lf 129207851638955)) (node (node (lf 10846928735012546469922) (lf 3514795) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 12953559227) (lf 123709622509721) (lf 1080995317913796814))) (node (node (node (lf 47832447000599) (lf 2072701) (lf 47832447000599) (lf 47832447000599)) (node (lf 11611234469) (lf 128654135607336) (lf 11611234469) (lf 11611234469)) (lf 13624713411) (lf 141302345490641)) (node (node (lf 1286173) (lf 3375385) (lf 1286173) (lf 1286173)) (node (lf 1532083) (lf 1785946) (lf 1532083) (lf 1532083)) (lf 120410282221763) (lf 128108608643271)) (node (node (lf 1008894837821505688) (lf 3457347) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 136902151184567) (lf 5839167571) (lf 68727060930661)) (node (node (lf 1035927981531660455) (lf 3441003) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 9298023808194401632412) (lf 104576584825608357357961242) (lf 141303419363561))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34860ce88389a3f1ef437a4d1d99522f1a68dc3cb113534661c7886a9a2f15fc2ce4d1599521b1a689cb9b0d8d2d2e4188b4b10a125ee0fa871e91a323444bd4d1180fe343e1788338969b2d344f34d0d86f20bf41914d0b8ad61fc2684c56b0ff1341e25e86f89a0b0dcc2354d0389321b12680c5891179081e10380b499ff01fc201833899fb122c2d54cfb83ae1be267cc5830b0a2d823bbc69b0eee12743624cf78e4e227c435495592aa293447f4cf590e61dd44444cf38d361db43624cf189b602d2499c0071266230651e88c099df057c473c8e7005533b625985b88e9f01fc2dc451984ea09bc21e44f38e9e1d2c28c84f299d70564205843a99d327bc4698a2d1095236646c801e99cf337c4454b4f969e28c2672c49b0d892fde24d8ca90d8922fe5fb86c4917b22fc45e4ce3897a16d2670ca371362167266fca451197232c518884e99bb221c464c8c91481336e3628cd9969e279a66bc49b19ab1b144f4859a89d713c42758b60933328ec4cc44af88fe14a42574cd3832e0d1419347ab914e1eaa630c57518c1334602780a0999f07bc11d4bfd87f22ff2666c52f0a5a1b8a665c7d903e61c5a664c37b06a133166628cc78f5a2252662cc1f112932762678c9c998721042668cbf0e2a17543ec87d71983027c0194cbf801a133465ec71519771c6c3ec81f899731f644104cb5912a1eb43d78cb4996f1aac37347ab912a1eac3d48cb5804e32ce1fc88989963004c05c4caf95e617645704cad87ea0c92655c6550d152ebe3ec8bae99532e6c4254ca7855a2062652c28d004d328e16f823c91932324650ca2f1095327e0f38354932728644c94c9d8fae1c5264dc76b0dc532665f98a2e992f1a5c0e68716992b0e444364c93872221aa648c1cd06a9323e46989b50b6924de6468936937328cc4dc4c8d949a26d2645c2cb042932265e489e292db23ac505896c990f20cc642c1c70e5e1b92641c6a1190312f437a4c7f8d5a20e263ec06901ea014a63dc1c70e5e1ab43c886e4980f0e1c60349cb9476272a63cc2ff07be0c8a63bc38705ca1182477c9d3118f00ac46388ee98eb15ac33a4c7393de29344c64c718b0e18f42ff49ab9356290c4eb4c6f88fa134a636c37910dd31ae07a83c898d31e940134c6787ea2262632c211128323444a0493b946624ea631cbf7178d31863d28822988f1ea46234c5f969a26b262ec6990de9316e34c86f8985b10546164c5983de1c5a62bc5571041315615a803298a7232c4ec4c518e4e21a2627c37910d931361c5886c9897193c2e84c49931e279652189e4988f1eac0134c4596ba24da621ca37120f277c4834c41907a2eea61fcbc913a925c64aa8a4d12e130f64658a30921728ec4854c3b946228cc4ba4c39829610a261bc77f178930d6285861098670fd41b9846498630b942344c2f87d60f0a616c30506a530ae19086e8985328d44fa86f6984f129c0134c25907e0bf41bc8352927b0f4444548cd919a24f2611c6590a12184a610c4a10b49307e3d78026983b0e544354c1b899a175260cc88b182f28bc60aca431481304e4648a411115304641e85dd115e21a2607c5d910dd30361c5886a981723244f84c0985fa0dcc1a94bd397a60842603c2e508d5301617e8375069d300e1ca82e5047530064d588c917ff28bc4274bfd87ee009a5fdc2fd06ea0d524d8c8cf13612fe6451886c97ef167c4f4c9e9143226ba5fac98f17e7290c4d54bf1871e21ba5f7c6f517db2f245164beb946228cc50a4be98c32222a5f3c4bb0de92f964c98a19146924d6515893497c7228c5f0c37f10d5258e469896297a72f4c49e4bdf932a24fa5eec72310d12656467899497b713142da85450de92f661c588ad10d5262e4748a2b13152f5e350883097ab161c32384c50b692f4e4668bd1946a21425e7c2fd107e0de41aa4bcd915621a25e5c4c50d421f2437a4947921a282c4a34bc9949a27ba5e3c49b0d912f1634c86c69787129c2d18bc186522efe1f98bbd87e2009a5ddc5d90ba12ee637386e50a621e9c0134bb78dce1b9429884a8974f155c5d34bb584ba1da25d9c69b0eda1d2a5d8c1e90e561c6a5d7c7d700652eb63e88768975720ec41c4ba98d361dd43a449fb949a27ea5d3c2b900652e962958283004d2e8e2958610974327bc5268936973f14ac44a4b9d8d6220e25cdc9e5148628ba5ccc08501062e525cbc95b13eb28644fa4b9583b607745a9cb53000d2e4e02a859c972306ac3744b8f87862e360a5860c971703d43064b8988320f0a5c3ca350d8a2e1646689e8970701fc19c4b81904e2dfe24d859a96fb075c19b4b7796ee26d25bdc6b310712de646489ab0b392dde46989a896eb0fbc5ac4b7387de2dc61f6802696df0c2c5b6c30d001d2dae3b18769051e2da6295802696cf0ad40d448e791ce236e00f88c39186236a5b2c7bf0ded22f645e800696c71ae4285876696c3001c00f88bd147623624cfc007133e28ec45e4b5f866e28b45aeca4d12a92d6e37c8b0296b31e843cf802696af0bfc1ef83c296ab14142444b538056230451e88e696a3239c0154b4f910e2d364658a449697287c5268a2c9693120423f8760968f025c2e94b4583de1c6a5a1c1b9064d2d0603785a896770d844274b3996722cec0e38b3f95162cf61b58a6c96772ce41b28361038e29c259cc35b0645) (q (ReplayFast.packedGroup 6 0x23de51d88f6924728cc491497f9486377a487ca43121d25f652189c292cb290c4b24921949a2482475ca4d11d525a652689c091db25f4476413792fa04da4a9c97d12d124264be89089223277c488494b93be26f223dca1908f509ee50c827a832b28640ca4831945220c2492ca271061248e51188309243287c418491f944a20c22c8c9a70b21244e4d2859088f725fc23d4911930211ea17dc95305f509ee4a5827a832b248c0ca490f92420652476c925032923ae48f8194826f244c09b48e3922204da089c90f022500ae476802a91bf23ac015401f91c6007a46ec8dd003d231646f801e800f23140034bb58d762ed26dcc77f1b7135ce35a8d7299131a646444d4f80a2353a6f7c6991bdd39863568e6099a70c1c6694e838f7e320a60ec7311839380e1838e029cef210c73b4e05908638126f5c37d1bd530be17f8c2e9b53210c6d44ccb8d6e332a5d6c6b317592ec635b8bb0975321cc5d44423907a108a740c38b18f138861c38e209ba714a46e94e7f8e6221ba676c33d067207344178ced0e3939f60dc81c304c139ee41682f303661b1a73cc27d05d539de1828e049ceb14243b34e7387ca2262738c4cf0e3d2f5e348868b02f617ba510ca4314422f5a737c81b0a9a208a736c5090d661f6c3b0405f80be0482735ca41109d39a60e684b30e35399e0e28026993b210464e4e658eb21842731c841107127f652189fc9cc31e6c3b085290dc529065208a2e9cbf05141e14e5d8b0e2b3a72dc7950f2e009a72cc25507812396472802a9caf13f43b04e5585060982729c14f0ced394627284e708de127a727c2a505460cda725cb6f1c9539360cc83c09c9703bc1e148e1803e27444704e498b0e16d2723c82b0d8903be077800e9c8b1dac3744e4390e639063b788889c7f18645684e3d903614bc4104e3b891613824b6c96d0055230646080069c730b34461c01f1186253a4c3ca2b130d38de14c8297066d38d612d83c0930b28f44c24e1f8356387a719c1a1033e0f02718c8750c32221a520ca4314822222717c2af079138b634184609c57076c35286f688231f143e3802b12da1042714c1ab0479389e12e83c09c4b122c3644e23907a21ba710c1c718f1387e0e682329c3b04e408a817e9c1f383c37a4e1b8e6221aa70cc3cb111128463f889ef942227ba70bc46908c604740bf4e1589921732709c507091138462c38ad09c1f20ac2dc4e0d8fe62224705cc151425382603a834e9c0f0f241e0811916d531a601588e511a91ece3d38c688f631ec401287b2931328ec4c44e0583de0d42701c1f506b1380601180210f692eee44c84258c1a18241478119173e009a211c14702962eea1abc425005a108a1a7c357106a0d3a62cc84318b137fe25e884b1a4e16ea6feca4513b218bc44581090ce537ee26885490aae20726fcc421174d37de29b85b49beb114c22283509be7052c2134df18ad61efc3b787f09bdf21345f686f89bdb0c9c191811f00e537ae20e809306a537a655783d11589379e297857699af1a6466b4de586ba378e1788403066d37863998d1899ab160466a4ddf944220c26eec1bb0dc92dfe2c08b7e9bb717642d34dd9828e17526ebc6990d362c6a6eac1190c21239651d88e49ba711fc2874c898dea32243624dd1823e311a698c8311a6216d2503ca3b140d372e2598dca9b9f00ac04388eb141623f26e6c59b13d21b226e5c0750b7137266cb85b49b8f126c2708bf50b3537164398775110d370e16587f89b831dfc24d8dbf910e317c2cd49ad946626b26dec825110d36ee18288389b73221c5a686c693cf28cc4f349039466240a6dbc8ad18a136d64568c4c9b671d7c3094991946626426d8c0690649257e4be895e9b5f1d7c1e44dad838e08ca6d5c05101ed36a63558da49b4f210400584cd014217526d2c2fd1071368e34c877f19c9368624d85a09b3f0e4c2304d939486364a6cec4010875366e25e8d998b6a1bd46cbc9f51375314641d8c509b2b07a438b4d4b870e352a6c9ca41110d364669388529b1f12cc2da4a179432285a6c6c4bd1b1715ac2704d89909632642cd4d87860620e26c2c6ab038e1c943734d8396ba26a26c0c7250dc50cce19986fa9aff0ce45cc833691d323a40154d7d897a16e25f7cbef109535ee4648d769af31c8437149dd93be27726bbc8730ede221a6bacc17112135ce25286e30e0a12226b8c587136935be0b089b51adb35a4339493d90ee24f26b5c827111535a664689d49acf21343bf8b4e9acb1a6467d4a11949a28426b1c7e50ec1358617f83c29abf01bc0694d5d969e21326adcc1513ad35661c280d09aaf28c46a04d55860a0f0268fc4b31a3d233e46789dc9aa701a41944d5180de0e6a6a7cd33107135362f08c949a97071c11e4d498ed61b126a3c59b179226a24c5c98b005528c6518884a9a8b05843394d4383ae1bda6a0c56b0ce1302e0eb88310dee302c5104959946625624f9ca3313e534fe04b837d01a134f667088509a771acc3b04d3986da213a467cd09119e286a69bc4b3191d34d64de89df12b934ce004800b0d7934c64db8a43144134be2bf84bd093616d45bb859a98a70db40b0884f0ce628c66298a309a5b0f2c4454d2b8596084a694c36f10a1313e41f8c4e9a4f323451649b580fe16da469c07f11a626d42db4d2585961fca691c57f0b35) (ReplayFast.packedGroup 6 0x127c4c388dc9ff70b1c3fc4ff993b237f478588d89fef0f4c3c388889feb19c46ad8886925324a40098ebb00ee138c0da848f11813fce14d82a304253fc6109821104de0b427f7c36902c210ea7aac41d1ea93fb635281d10ded3fae2d28fe988fe3f9e29484aa9fcb126c5704fe39e9a20e27f0c4970b353f7e25e84e09fbb235c46e4fdb9f9613827ecc671025619da79ec1ab1e793f5e2c0859a9f9b12d47e64fd58d5e1ac40074fd38bb6169a7e8c76b1a153ea628e8f308e8f3ea40b2419383261d1a6c7c57f1b1d3f3e60a89569f9b16242da4fcb991a26327e4c78b11b13f1e2bf85b49ab3025c2f08d589f8b0c1c0074f0d8cea3c347e1c15711cd3f0625984889f5b3eb43044fbf8f221b8a7dec56b1e613eee4a182489f63186c7d84fb98ad6350408586748ee3159c3b887f09f6f0c1c7dac6bb10713ece11f83a89f6303642ff4faf8026138a7d6c1450c213eae0b18fa991be246a7d3c6750a3a19ca7d2c1f70e3d3e8e2458f309f4307c41a84f9f92ca25ca237c01309ca11bc2734f9d96b2226a7cdc79911353e667908b509f2f12cc2724f958f321ba27c9c01509c93e4651a89f50df53e3e3c589c296bf075c5af884c9f1b149c2bb4f8b87a2058421b4f899a822cc271fc6291c7d3e1e04b884506a53e16096803d01c13e0e00980b69f0304d43218b509eff1a6436446358c6a271e46289c69efb25941d54f7b949227743394f0b8c5a3c2a7bcc5bb0b6a01040434f77969a22227bac72d17c13dce23e800e9de70dfc77947478e8e09227b8c58b007a16da7b7c4a50b493db648680e08b23000400285909ed7242c46c4f13907e17847894f6993ea247a7b3c5430b690fe644a889907f210927b2c83b0e3d3d8e02c80b89ec31a7c34e88c09ebf160c2c288c09ebb1ab43724f5b8d563bec2668bb6892323945a888e9000e236479084909eb3067c12f4f578cb23d5620d80329ea712a43744f518afe2bca7a7cacd08062a7a7a6c3070612003a7a5c8451e8e17547a4c65900653d1e26780329e8b126c2cd882b178d3d0e14d82a3041d11d623a897e8923160c248859a9e8321147894f3f8b361a5c79ec48b0dd13cee24d86cc928f03844a382489e470e5c41e8f229e731aec12987629e6f15fc2db4f358026084a795c6ab0f223caa799c6ad0f3a1ba2798c01309cd3cbe3558f2b8e421b922b4c7810ad21fc21fcc3f917fa2e7c29886111e5616aa794c01f139218e2212c899084a22525ddc899112a0a3c5dd8f290f321eb40138119023e18442d58f2d8aa2374a794c899112a0a3c5dd8f29023e009c5cf86111e57012474e4f29851e16ac29884ab004e11fc6ea4f278d4a2d4a792c7d10e293c8e2f0886c9e4318ac31388da8b2f20ac2cb86c89e3f0c2441c4f1d8b06161445e4f1b8c4e3c2a78cc58f000d3c5e3c7801f140911be23784c6968f21145a34f158bb220f44344f13812e1742788c58d12fd3c3e0ea81d116a5260e0ab88e513053c3630b8f0b8aca19c2784c2cb08693c1e04b835283c70854109818703c526ae4d5859a991f323c5164f05891606ac65b4f03897a34c2780c79911293bfe1cb887097c320fc5f04efd8aae134277dc6ab0e4620ec38a4ef98596342277bc4a509113bd635586e29de720fc4364ef1906e0d4a777c72710d53bae41f8eea84f706c41e682c5048209ea776c83f0bce3bae1c2886c9dd303745b04ee7918223e40434ee58bce3b82771c8f311b9274616589d09dc30e5c436427b8ef209ea76fc87d15fd3b7644a88991db70fe45ac4ed991f623a276bc1631dab231448d4ed38c4e3b4624e859a9d9f161c2db4ecd961a2bcc31e8afe9d970bc419b4ec9849e1d92763c40307a210d2762c25d1c0d3b0e03883f306493b0603f85ba9d7f3afc536836f14a13afe1b38365149d3af654b877515253aee1b7801304293ae6586861915fd3ade09f817e9d6b1ecc01384a70dd13ace15982b703513ac612e8e5b0ec53abe72d87609d5b00c42a88eab8ed2282c12f4ea98aaa15442444ea782920292752c54b0af53a6e74d8ea396561dd458c4ea196562cc45918e9f8f7e1d2274ec14501ed3a6e5958e9716313a666eb87750d893a5e34d86c49987330c592877516253a562b5801309c9359658c8a871646359454f4e938cba1564330802d02921f9438285d29d2315643f28e8f805a198a746c6bb0cbf0c0441c465d8cbe00bc32e4e8b8ffe20243b04e8990ee2ada743c6b910713a160a480a29cf31ad438a4e03860220e40ce83229bbf0c941958301039533166628a6d06be293a662c36906ba2942661c76f0efe2c4265fc0f70c212ec604e8352949b21d443b8aa694870ba41448a3d84fa1d8a51dc47f0942289a512c00906062892519c73d0e2d28ae01180f6945325fc37c85b18b620cea513c76114161eea512c06914470c9c192828b0395287e201835d08692866285848894171d84141876893bf05841b4843c93a30bc4201835d03ae0cdc4b88434938706c45e249c18d6a330a4dec8a91989269e35a8cbe934b210c701498190762ec24b7c2a71cf1007e4b7801e923b25bc48e492f92de24ba015c9d10055237e50588de918b282c46242fb94560bea003ca2b000d24ae515892a91f728ac47d48f3945623ca46bca2b11ad24a651e8928922728ec48949439476250a498ca3b1261))) (q (q (ReplayFast.packedGroup 6 0x9a8dfc8c7141d2d9e35d8751051a2d9c70351bd8e562fc28ddc88711161e141ea88d8a00b2f246469004a3730f8c0768120a36f0ae4215802f0fc546d6165884d17d61fca8d9c76d19c946c635886e8a35f196c078860c9e3317642d2458d8b1a3c628d6c2ff211d46ae3eb86550ab546a644c889507de311a8d3cb5907fa22628d2c5ab0dc20ca28d1c729234307b438b4d038f12340a8cfcf0b0ce219cc2af810911cd42f641e90bca33b0524050519b99be222c3358c3aa3330c048cbc303001d465618186b3106a0c0400782fd05fe3aac295847f09061c5438f81f91b0a464e39487baa323444c1798006a31f007c502878ca31b21345cd8cf2a31701a403880f8a137426c306518982be18ac3395187828e028a8c2c2c911cd460e29884aaa1b34364425518191463b728bfc5290a1945f614382eaa2f70db40b08c3a9197232c4ba5179823203da8bbc8a5112945d613f825ea2e7046c2334dad870e36b2822c539208945c61928329071e072a8b7c8410e3d45b60be8690a2d71acc3e88718a2cf1a648af915d22ca459a8b4c5b90a8216da8aecbc5138645728b3cf0f16a2083c13988daa2cb07547a186f6a2c701f42db812b016545864548edca2bf06c48aec1af16c139de1bd84151ced456e1bd834ea2b301fc0594c999932167a8abc09f06a545563998870a06b22bc81a51538d661f74860515180263cc488884e2a29f222441286c6a29b0b144ef514b8282028a3fec7fd0d2145263948c58a28f12f44b6c5870c7a16d2209c96d0825451603e9144826f036c2038136a28b192479b5143858a06c41075141897a126c7d7513f93ca2f1a898c013226144f61548468a27711942308815116544e620e80a2a26f123c34e86c8992301d464851358ae62062440c82711023622899c8d5002944c625b84e2a25f161c31e85b6a25b18a4691512b914621aa81fc72b207d44a60f78e05224208ca893c6a5000d449630491238ab21d82890c2ab05d5447e1be80971859447615a81faa2370adc0fd5119982a25ca88bc1fb06b144560b9868c852f0a8414b84349f2b1ab47ca511385ea16144bf51118a6e15b2887c48d16c1443624d8ce51056167a676c959137233b2885c3eb065144264398a20a20f187c43a888aa20b227c62851038b02187c2ce51019156314287fc2cb21fb15ac3fb50fb9266078287cc26f086943de12d83c89fbb3f7400a50f584b61da2879c2b9085130ee4278c3b086d43c609d80a6a1df1cac43750ed892a001a875c90712f1275619d8b5d13a943a60fc871ea1cf00e406f50e580f60ce2871c84f21c3349c2dc496b918a25aa86fc631110d40ee2f4903a887f0c9c21f8328a1bb257c19d50db810a16da1edc8c512d60f6a86cc921145930a60eb83651852213286bc3df0781302e3df86a11815435615682e8a1a710ec0848434a1a3146c28e8d22a19f432c21b810b219b041c68b50cb8222043468b50c98586393c3f950c78c7a3502862c1eb08360d3a861c2a304ee239a860c25b0ec51b0660a86c1110d42fe2ca897e8d832fcc4bf86c10b35344e689884ca17b177485dc8af189942e678e90b7924e06ca85ac69d0d3e22f2859c239047a0aa417550b1873221b2857c69110c21a32856c2cb143d42ae492894b0e9d42a606980cf02760602853c57f19c635a46a050a58f261d82851cd4113b2275c4dc8c150b6a209c44350a1893a12545b0509f924228fa84ec7db1d55426e2a88610a1331e2c1eb8890a12f175c2d350958f3a1e6c013509383ae1a8c19d8083000d42461c8908f80de0c923dcc02300421ee2846c5b92117365c37c4c7398e61392844c1d700fe12f4009874f137626fc466890912be084c05b842f0679421e25e80130e9e3f2c2725085898613145a9508387f60ff4013483192be20c2840c531112941fe5dd8899112a0fb41f78531004d41f6013800f00ce169a83dc0ed0c2141e62c38922a0ef01fc535507587860a041e4507387a22742838c7f120df2fac426506d853a0634123506b9ac20f1c1588e54a0d3071c372506785961fda832c83900960c2c007506393ca284a830c3d902b610f282fc3392086102c472505b912a2264147905b004e14bc345869508a2417609f817ca0b7047c2d3505989361604809d0130d89415e0e390558f3a1e6c1918327023e009a792c6b31e49414e1bc8350a0a3236c823504f871231e2826c1410141412e35a90498d6e003a823c541208b04d45a8504386720a8419d50418b1212d42dc503f83de0e0c11c4f75915a3dd25decec317792d963508b64a07b1b7436f85329d5720dc755503b82f6034a81cc7d10e2d32ae2b98caaa06f174c2aa8c6ea06b178c7795033894e35e2818c5750d2940be2c085fea05b0b8c40f502b914a2262814c57f1b2216da813c909137d40964578ef2a0471dfc3f850218afe323a4a9c9531495407e4d88924a03b0b0c21a501b82f61a3a80cc47d09552f7641d8bdca02f120c2a784d099671a3c34a854b0af126f665989bca02b195c32a8032a0272e1448f50118bca169a60fc7ad183d403e08d8694a01b125c2704d3f82f6177c69f500b94261fc2804c61d0b35401e25e90058dea20ac2da500390761c9c43750019fee3ffc46c862d0f0a221a7ffc62f07aa222a7d0c3071f413f0e2b58d411e1619d43178fc29ffb) (ReplayFast.packedGroup 6 0x1d8a99ec02709fe18223fec7fb0ff94b0642183550e364b0438b533b8c76350299cce0b0fe14cde2e89335808e028272fc14b1cbd260e72889830ce94cce25d855f09c94cc641a88370e3639e4997c2b703f13f6e7ed85b8a65b12ac2d5519190524642995cb3710ea2bfa994c3eb156d4c9e3b387610566097a992c7610eca1aec991c2b104bd469e8d38894a1df20ec8775155872a22b48aa5321897a3a0c6cbcd970b754c7e2a784830a194c76006850704c14c6e281802701ce183298cc09d06b14c5e26893158016028a989c5790d214b4e0a092d2a357133c2b991aaa623046c0be530f82964c22986c7210e2d4c2e24d84e0a613050c306530781da0f1a982c2550ec54c0e15c9301829600ca97fc1d703b606ca97ec5670932138297dc8d911ba23944958e7b21911a4e0bd8692a0db41b44a188d89f7728e44688a2d16ba28bc4b28c1510ee0f44178893d24463fdc76583ab07521494082876f11b20a5c0c68fbaa1cf180c2fe812f21cd4be634d8b4aa5ef052c348409b8136003a97ac76b0aba2062979c5471f194bc62bf8dc0a5df05cc34752ed84fa0b9a975c68102f2396c40f4cc983d63322021c04301bd4ba60f48238a5cf17742e652e583ee1c5a971c8d91286091a970c50b0a0603b407a802716ce003a96fc65100654b760f981a8a5b7126c644c4bd19114b662bf8cd6a5af18f433852d595621dfc55552d3809a03da968c35f08063e2a6c5c49b1b1538fe34c86c495eb38fc569861f15e94b3e3228f0ea59b12bc30452cb83d60d42964c25b1c0d4b1e2bf84bd093615ac7ed8ce2a58b1dac3b08cc2a5870aac11d52c1828e2e9a925c2b70065485e04f85d0a39b38fc443500190ee40027adc6b923993a663918f5a97631cfc74c47e186122ec238ec117004d1c6638e87188fbf1f7c01887e0a32320b48c84dbf90e636fa844c35d211147763df9216a39b13e48ee4a3b890228ea8e4c69b23993ffe43b8ffea0671e948194ff790ee3fda7d8c87d1f613ab62ac8eac934f21044d351b38d3646ca8d1c7d923452ec64228bb0a18b1aec8e4426d86f643120c9c26d03253bde3578ef69eb30abc7ac51e98a9e492a36ac6d523d145d60cc9174a09b0134826514b809a452a6b5c62910a628bc5f98c151ad6166a95fc84510714af648489b2a5770bc419d52b987964ade02a8324a56b00240e08deca567186449e52b1861620e2677c15919dd4abe4518894a55b004c1b48214a557065c38d4a118ad61efc5088e82a5530bf4422809706ee0d527ccc7c71f314a9e17e8ded242200248e552a5801603da951c5e101a54a863968bd8a53f0f44856529d894a16aa334c4e10cd2338a94dc06f25330e341935297838e4a561c38322a52709d4138820ea52343744fc528f8e4620ec4374fa393223e8c78c4cd98d323362946c199039525ae1f5889a87bb25ac1ee4c6998d20052945c49b03561684944c05506554a1e12e8762a50b020c19d4e4797e62794723528383ce0d42940c4031a1d49fe21b843d05320b3a93ec437087a236c14c894f059d49ee1b680592476209c69e52798012065c6f64e479c8e166a93bc49b24eb18a466d514f87ae14648a752738d3e061c3635271a37e1f3a909c69b242549be0d58d14a4db27943624c4586763114108526b80260da40b082cb0ad619d44ec89db1276264450b82151e621b0c68452698bce400a933c49d1b11499613982790879498e292851f0ced498613882cea4bf015448080b8a4bb1a6437b525b85fa414a92cc7750d3633d43639257879606ac19152558c323712929c197039549461b5884ca49f1e0c46c524d907a20e2925c48309a549263c98894a48f042c21b52458bca357a6ddc8451b7528ee2528a3a9c1f12f470752438fca1d8a920c00901ed48fe09885b6a47b04c44734d939b2626da91dc3d90c66222a7f0c6311fc148e61c2886ea46f0d8419e51858586461291ac72310d548ce03a8c24a46306ac49d8214a45f0f5c3c38e6aa45b0dec7024f678a8a3d9a915c1c1065123be477864a9917004c1b48c8aa4531dfc66e522789161b8a912c8871937122c64d522390ee0f44444522180e60ca290fc3d70869487617f8328a43714e42a287f0a433142c3044b458e4a2d1290bc6a11b3548564148b82a4271db468a5211864e011c6f64485890a134a907c273086948363b587ed11360f2c21a422386b2088c1a9520b90962e6c3644ce999d23a0a904c155086d481e07a83c6a40b1dd4363520391e6016a900c61f1aed336e3bf8cda9b7f1dbc6df51ff991a25b28fec6610ba147ee3148d76a3f303d430851f79be218a45098c151aed47d62b5849b0fe2418c36251f38c7647c66468ce299b318a424d8cd70d8a209c66c51ef948e221a8f6c481095547ae4f289b6a3d312048c151e792fe255c5c151e5809e20e28f1c0d301a2011c053471d90661c728f0c8431071477e03785a6a3bb1e6c25187610aae12228edc41523b2045c5ab51d986e60c928ebc3d115114756172881aa3271c948c951d3907e1ccc1c1886aa3a30fac8e7c2ff078147363b687488b6320bc2d84fe796923f9a8e5c355223a0d4a7cfc00b00e5287e20182f1143e3e7c1d451c984ba1d9a8e0c3270646047c8e051c785fe0c8c8e2c3e707d2009a8e1c3010d620c9c19186e50dce047c29891c1851e)) (q (ReplayFast.packedGroup 6 0x18ec862873321360ed444d830b0062523441981a3293e10544568ee515e6527483b8a9ea93f1c9c3998031005e10a4173881f10c60d5403a949d966e2bcc59184bd1d3647ac2dd549b8892111c40f54998712423aa40d387001a520439684aca90b2cd459b8ae1290a2c32a4bcb352917482c58c547d85ce22dc40f5387861600c49c3909b077a524ca3e86b10dbe1cc4a458838a8fb0c2c9c3949321360ed444d848b28fa154432890c51be337c459b5495871e4e4a6f8cdf11661418e1c783229be32c345958b231d36418c6f8547d801a51f430454938d6e2eaa8eed1dd15e552465868ae1164618a4853548f897a2c728eecb3116564774591548d8616184441c83bd291720fc0ff81a8a91300342564dd79bae2c443508b0e869b06a40ff834d1071519ea339487a90e2bcaa41c87316554e1e185802f28f61ac436f94812136129c1de83b501da20e40d480270e164e1ca2a829105be1ceaa40d47b0dbe1ac418594810cb21544a44883929061842a44c6b129115196a328b2ca9130c2c41c86110e160ef40d45487961a44b45705465964e2b74a328b08a90b18a46c45483908e0ef41a681a8a9030034304947f89f612a2a3dc00d28f651f627d84aaa8f7426c1da889b091651e6862946da8da2cdaa3bca2f13ca3a6aa3ac89b112a0f9445d546da8da3a6aa39cb2924262c5aa38c847107151be3148b00a8db2e1451a946b90962cd2a34c69b2415519e4d78b851d3551963148dbea8c718a46bd54618c522afaa2fc52d0951517642085d2a8b7196c0195459804e140c757545785fe1d8c3ca8e5b260f47149835455856a10a2a29c141009a029aa28c76d289f1a6c809544d897a15fc27089951249512e0698e7f00311a4e458869297db49745f6884ca8930c341e45447881a103c5a85445838e510e1c3832aa8831aac2e985d10aaa1212a1fc1570ce604cc05b543d83aa50ee3e586f6a8732efc818c8b1206150de3bf8d14a86b0b64a19c41b08d150c617287290475442e17f910aa85f0bbc1789329065150b684d8dd30c2150ae8cc8328a853226444a8799183e046408f9427a13618446e985aaa84b207c40c82a704fa1cbc17354239a46166c2c08ae2a757009c5df93aaa5d306e497454218e5e4d4aa0fc2f9124150768cc8838a83720dc19353f38d5607a49f954198d561c5438f872503f1505e355872503762edaa0ac48b1b0941be1b582cb20dd326e50b89930fe2326c27054138bb6477aa08c1c306553f760af81611fb94d7e037935ea0df41bc684540f8e3e1c64355873ca81b1aac39287169dd30364774540b86d63c22a04cbf30b35501e5428a69165e3a545855405861200cc0fb931892a7254c1d554039216037aa00d40107910df61be834ea8030abc1ac53ff83d60d3a9fec5ab017a16929fdc67b0b49395616c8232834f069c72a53f9899a003a9fbc41f084200ca9fac16116192d163558b44a7e71c9438d53f1883a106c7a353efa09620e29f6c4cd0e3d4fae1bd93a6a7d310541e1538f83de0dec394938ea7cf0274825538fa58248b27d3c2ab103d3ca65668a87163218ec53588490e7a004c4298a2f146a28dc51c89e504f6241c4ee88d1271e2c3433085f302c23e2c62985f50b2602e47d3810f1e514e3e2eb867b0cf22b8440f876b19c940ae44a938f20554c0e2ac93029ec7056c7b153e5813a17529f1c3d51c714f863ee87db00654f7e410881905120b9a9eec92b11b94f6e1e58be8a7b3142c99353d785fa0dd47024e0d859638329eac11d02f94f4e1e58324a7a30bf41ba93a6a79f00dc045539787a23e2c9cb8972a79b4c44348511189c6444427353cb847608e414282eaa7930bf41ba92caa7874f0c03993c7804e129c2d253c38046046c9e153c587fe008c08e93c38af21a329e0cded00e600840e54c4386de004c4298c4301694efe1b7801317a54ef614282e8a777152426853b983820c9a9dbc1c923821ba29dacb23150e361458c531b8ca64c6a9d9c7d505b620729d8c6110c1205143314d318afe34c29d7c2a905d14eb63b28761034e097a806d0d1201943862bf90e110954eae0358324a7530fac4b5832500d6311a9d3c1ef10860d529d2c61f0c054e8e306860901da140c01353a18e6e324a9cfc83d0bb217329cec3ed1cb14e6e1ba82fd238129469cd8a5506c229429cdc36d06ce2a2a9ccca6306da2b1282ec69520ba1a2a4d5c615093626ac96b42638502098a9cbcc1517d14e561658feea72706e41915391913222549c7c7a921053bf638b8efd0e353eee2018fbaa71b0964019538b8d422d2a9c4c4d10e3d4e1e0fa81e70e754e1660f889aa707204c3475381878e050c07c537f87c60f84013537d96e6226a9bdc899112a0fbc60f5379864635441945377914a46a29bac41506a1483e13c920ea1f309d487c5373877a4c8a9b8c7d326df1f540194be98bea29345f4536d9612185457d536b84f20f6a9b4c57f16954d9e2c1858517294d961e083c304aa4d8e0768026a6c31e4c3b2535f8bb616a29aec1b9001d481634d9204a6b7005c11953598d6a003a9abc28d06514d5629885aaa6a7071c83486e726a314c48e0534f8b923a9a9a6cbc916ba33ec416833a9f770d847dd884ca6970a3c146832aa6934464911534780d60e246ef53458c5237129a1cb3b2683100c7dd533f96b2) (ReplayFast.packedGroup 6 0x2c8c25e857f0d421efc6cc54e5945e30549268888a97f0eec3688da506ad522e0328052a8ab2cd44268a3513262a1c5358af3164612f47d7532185fa48441aa524d96561dbc5984f7d95b22b3c5468ad714ae4c8456d4f49805e374ca564f299efa28ba65fc8390c1a182402894e887770d3465f930f1e5250b407a83b501da0eec44d94e90c12493420b84151e92535c96f848b0cc6003c2ac85550a961284240802721d253dc8168df0a49b32fc794834d285a03d4a748609076a226c1dd80ed077a4c3c24594e5085243cca2a80310556003c23e84a10902009c148924d29163d94a5f81c30e6d52fe39990912939522e0d5948b297e070c39e548ba9162cd2926c64f22de52bc92688b7103e1cd2a72d4d7107e5392a74c47f001d3ca665f930f080253a444d942d112a539c08c84450b4e03dc969886100a23fa4304867b084e0d5c01882b9056a0aac3318845257e176c5fd83550d2e0d6c55b8b2b1e522cd2a74ccbf261e5414a749509085653fca8195172a49540e9879509085600c433195032a4b122c6545509a61e106ca8892df09165424a3695218bce54843958df0aa470bf4193550baa16003aa90cb0d14d62cc454394d90ad631266248f30aa17011c8e554e9997e4c3ca74952108560ae4155950b29fd548665f950529d240d4a6b551f99122c8aa8dc373144553a665f930f2a3610ac01882b9055653a4a84d30f2a115476023800eaa37541465f930f09165444a8d85a31eae198c2ac854b293651b439988ad103e0b8c2208ddeaa3751b4a8cc8ad1de554467f48608aa1b0274264800eaa0b32fc987834d084e0d5c15c82b529fe5414a86864f2a22545e2f19508aa2300c47ef95110e6954562d3951380d2003aa88c8430e3e1ad4a16800f009a4f4439e550d806222e433188452a1a1cd439b85d9070621b2a87c09d001d543645c950d0bb2313aa86c8452a1216f42e093d1281d541665f930f084e0ae415594ff00625414a85d5072a1350b4a7385a6aa0f19e433d881eaa0b52bc331881f116e540e6ed9501a9ce50b2a7fc0311ba618227efc47d09a12c7e4f58b85132a28d44288aef1fbe2c7aa74c48b295e207c430946ca9c752bc40f8861116d530e1c68324a95f14b42bb4cbf895e53a4a6194af29d212bca568cbf069a535c96694e3095a00cc24086510ab25374874c72b107643a2a71d4d7060a20fca7184af29fb1844a7dc0f5001d535e245946ca9ab075c5b254afa9d212bca56834d05720ad420b82ab083e184430480f5076a0eec007889b0902535465f848b295e535ca628f6529f32cac59894d915e62c8c4f18bc91d05535e327916f29b952be40f94f7116e193c33d868328a652bc1ad94f90e52375c59a94d7019a0154a7d8ab906c22a32a7dcb19166e2bcc751857f117d53e61ad801923c63314a6b8ac8a95f52bca6c54f790aa20e2a7ac2fd195953a625794ad29d153ce58c8ae116562cdc5988b0d0d3649da698c4bd1a6153c68bc889a99532cd465494eaa9df046496954ed956e21ec59554eb96322cac6798b30a9d312bc515ca2b0c21539e024947aa9cb003ca71c4811071519656e8b3315de15fca3254e1809a4134a3d80d29987330c44454df969a488aa6ecb1915c22cdc5918ea319b22c32a6cce9b166d28ae25684b1001628aaa6ac52d0961533e15582b9177e1114a66c52d103d5226011802507fd32fe23e84ac869b0d349878033299e5334a448cbea99b1ac436f94cc997f533c1a6930f006650b41da830b05560ae465f9493001a5354a6c94950e6d536e0de8290a9b3207c29684aaa9ab218c42a8e02997f533c65f942d076a226c1a6930f0066107c20b848b29aa2cd4a6b91ad071a1ce2a6bcb3714a252bc74d54d5a99e0d349878033285a0ed444d841f082e122ca6294bf8e5252faa67c34d261e00cc1588c55299e1ac436f94d3860206a2990c07f264153462de84d0a99f5224a67548b9bae522aa67c02d001a0024255802301ee50b2a64ccc329922c5aa44c6bb296d32fe1a6800d197e522435886df299a00cc079814b0c1e374c28184a8a99b0c2c15a94cb84ae06a2a64cb290eda2cbaa63ca5110995316a608b34a987226c1da8610a9832c645958acd16622a7c1b0918ca97f2cd459b9477297152f65438b3716462cac5988a9f1d36075c4f18bc916c952eea418b36a9732a1c9288acca96f0ae41588762a96b3a2459b54b39162207aa58d223159952be5c28a35109a2cd265fc00d0952008c2948cbf295b052c0a1860e997f002465f547f860e527c03881bd004d51ee08b80f6869b00bc1a6803108560c1c213947b28fe1b7c253949ea9570c1c8f0547f805e0d3400680090956008c07b909a9a0f2bcc6838b22a8f70034a3f947aa95321142e64c999932212aa53c6a10ded529656d857f15d9528e3df86a118515246a488af2a9432ff444d549f977e52361b98322a9032a942bf8aa28c170034004860b01ee008c254547b805e0d34006800928f612a2a37d46f15a951ee0118cbea70f226c2228894869b00c4185938721360ef4a3d86b10dbe1cbc390834ca8f7520484d83b511364e1c185800d091651ec399872709560094294852d218a182432c948d033a20e4848883f293b2a1c5958b3716322bcc5918a9f14d612f45d881d700fe0d8c9a689e2a91b182432c87270ab2)))) (q (q (q (ReplayFast.packedGroup 6 0x93cae5800eab9b1d94018825eab9707940d455c9805a1f94ad355c7805a1f92ae2c0f1001d570e73686b31fd254443b086110fba051401955c183860c8aadfc8b50d2204e40be55ad864a08b419455998afe404aabdd59d2a21525e2a98dd2a5bf194c96f4451864e0ca4a44845308a21a52794c34d1e52525cad6957b004614a4a8886112b5e3eb444d87ab01aa3a740268dab07964dc4acc8765047e0e9e55b8b35159a2a7c42582f1080628bc4b283a6a92f525c7f48faca9c7536c0075497a9c63ca424595ad2af60b9401180250a5212b4a8886112b5e3a742d3800926e2541c99387650d2e3d6412f80310cc6176c00b949703560e1c11955bdaa3a174aadac5a72b5e1424ada95bb8d7656e69c68762a9c73ca4ad6957b0046009429484ad2a221844ad78fad1d3a00249b8876504be169c01882db2a0e538aad3c0e701e2569aadbc14101e20d640cf800eab5b56b4794555f8cb6557aadad5b12b67093c01955b1ab4a009aad3d5a7004d56be304959b0c2156b67f487392b571f4469d55a99eb20d62ad3cf39001d5696033800eab474b4c1ac55a186a2003c0f88032ab3f150ca23559da85a169cacdc14529cd3ca6a6b951129da0d347f484ab095a1844011889b0f56035474e92d30796012402885a72b323ca43948d4f0b7e211a794cab7166a2a7c56694b905e2100c7945599ab321ce41ba954d043a0d3aaccc84310721c041ac55978fb20b74a595595908a174a878c0d3144a43c4067559396322cac59b94d9169a37125e8cb35153e53645358b8506ce2f42a3fd47f2a2556465df94991c3a119aa97d52f111637146f4558f87160c92ac6c6510ab5562e20f8032ab130c1441f8838ab0f1cb425555858e0620e2ac1c2b105560a42ac0cdbb1b5954e6240847f0ece52dc5a483bd0c26052ca9c557f90821732abec30523c155ee39784aaaaf32cac5988b351af62cdaabbc8412aeb2dbc41c5573a09a173aa94c2ff2a5155c6128800eaadf52dc12a87630ece14243f2556da18a003aab5c2b12ad310640195567828e00caab2c25d001d558e54b876f153155862ac87e4aabf211ca9a555d92e24e52aadc93d157155661b28b5eaaaf228c65a555595ca2bac57491f715d9554e4458b36aaa30ca4191837700e5553e61e884aaa5700bca95554d86ea548aaa5caa500fe294aaa4cbbf2889527e17e949eaa8f06a40075545a49a221aaa1c2fd065155061bb8322aa7f30046914c0b85e2302aa9ec3772a4554ee56f83d1157154e62ac80329ceb094c01986bb1ce9546e17e951aaa6f051c0a1800f0612014aa9acd872a673a34007553180a6003aa97caab127a2b02a96cbbf06493e9e15c8fa6aa5700c4215552791463bcaa84c8a31e453f9e17890129d5b0bc49b443578afe36221a6c34d06ae3ab4a9386d1296e3f9c252930f29ff53fc9844fe7aa123ab41ab950d1fcd54a68e28328aa4f3ab4a8483571fd23f9aa84cead06ae0d34a81d21926132e2c0074fe7a6061d941de8610825b04b44734ead86ae3f9c36894b7069a4c240a58eaca6130d5c7f386d1296e4c249924f49aa1a3d242544ead9d5a00ca992c6090a1200ca7f3d50306ae4c3ca889325001600cc2ac8fe6a64b0d341ab930f1fd2184407b8023004247b49934fe79fce4c94255550386ae0ae47f383baa8cb2a4c1b38a5ea64b00949924f49804a4c9a1ddc2b91d924c921abc3570776226c1da942c87770d341dd83571e921294a7d942c9e930d341dd86df06ae540c7a494650e5a1c8c019843f0ca2533aa32c34d07761b7c1ab95031e92519421f94e529d2003c01984a30c2219441de83b501da009c14882e328c551967a494650851540e01882b10556374c8fc8611001e0ed407684a3297d519621f8f49083e5192a7fc00f29cb00cc2a891f8a8cb1b446dd848b00664e1e3288f7d966a212c5178bf3290e2cda21fcb8b29d218221abc357270e10fa220c4a7088136b659a8d5396562cc45918cbf99d22bca21fc3bb087e129c25283570dbe0d34625c00f177e2ef61818d5288831b7c17e8373177a0c8a21fc3571e920eec36f86d1069a110421580311ba6312c39687231b5a32fc31d8f49085600c46e9838b28ca2efc251800f060610fc03094cf0c9e53fc7be54a5a94a15fca8154cf96562cdc5708b31164647dc58654558baa17342f0904c98973d24220842b0062374c1ab83bb0dbe312c6d6c8350c22539c21f4c4b869a0eec1ab84412a4e3d2421580311ba60ad415c8c4b28aa0aac15a86df0e760e1c6d69465002e2efc251800f0606018421f54559e92110421580311ba60ae41ab83bb0dbe122c39794cf28ca0d6c1c4949b295e193ca2a54658656539c3084c4b8da21c8438f847d29a213442e48c4b28c72cdc5958ae1166a2cc4a318b0c88833d241dd86df08820d0ca8695089eaf5434304444186ae106c1dd86df069a1104391873103f60dfc5e782fd06464a9ca918445017a3baa220c357296a3d241dd86df091654a47ab82fd1eaa0dcc19186510ab2152ca9183cb0882111402a881f28ca539456f8af10afe3262a72d4e510955436294847f095152a62e8950d295154a61dd834d2a4f1b4465f5517a03e348aa5fc291004d0d5e7a484270062374c1ab83bb0dbe52fc1a195098c22539ca915505a9fe2b82a81c76f15d553fe5958b3115e6) (ReplayFast.packedGroup 6 0x222c27084e30cde082421e513b8bea122c36f87210e5e129c3338593293e44eaaafc5e523bd44eea5a8ab7166a2cac59b8b23150e2bcc56684bd07a20daca07884b1cd628bc51a8a390ef61df460a899311a2222c271863504123f16085843c88a3122c7be8f29046212a4296950d0e42172c36f848b08a20154a73860f0c763e465918ae115e620042cf91f11351114617e953d0bde1142118c5cb01e23ca41a68fc51f22557ca8088b32c02129c5df95b5046244eca1655b5aa02122c5988b35150e2c34a09856b14d62f964258be51e615406a809096aabf3e44a31950d29a7193c30454bf916a193c307868b0bbe56fa7c8d4bf2abe3e427d4cbbf25293e46b008fa9094e122c8cc8f909f53580459a8667094e122c2fa8593296a2adc59b8a87153e49341b2884d1cd62efc8cc9579146a0f4c1ea9499132618d47d48a6aa97f557c36f848b166a52d459b8ae1150e2a7c926880106ca39ac64c919929570f2c02a8328a9472cc459a8b2b16462a1ca518a9e9f8b172c79486d1069a534ca55873b108a52fc04e8fc4ab674c4434754bf9e9a088aa55c6d1069a52fc04e94ab001d52fea5f8f4aab6352d455b8b35166e2b34543924d07a20dac73554d381e23ca4a69955f8e4a36b2a69cf290da257a439d54bf934a210c0fb800f06120d62a57cf4f156d503e59a8b2b1646212c3508a3526df27d46835343956a2aa43148aa28b9703c42e54a1f8292287a7c8cb31166a2c34543884b0ad62efca4c8a3514d6264c7984f51945e30547a4cab7166e2b349269222943f050430748019ea22b822e5c02f1ba63eb2078cf290dbe1b441a68a1f1e92129c89280f10b964dbc3b195bb2b66183440091250cc64dbc3b195b50b7e5072400c8b12b61172e0788f290da23d248928a1f0dbe5754a5795f081e3172c79486d11e9244942538a1f0e421b7c1a68801295e03c47c895a72abe18327c8cfad10061ffc7c8860d027e2efc2334f91977e52fa078c72f0e4200b40ff88011f5a22dca0787bd0eba03c4306863b0cb64d0a078c0f129a6003a2e5cf290da23d248928a1f0dbe3e44aea936f00661d8cadd95d3001e56cc184860d1072014c2e58662abe34dbc45b940eab6356c4816828105c61a0423355b184be56c416e95070b4d5756892936f2ba956ceaf295b31d69575689295bb0ec600cc00795d3054e093c2d395071d6a5726075860c9f233ca43688f49224a129c50f86df1e9a20e44228801295e527c4008721116e3e44a07d4250ec53e467d687bd0eba3e44aea860ca6874d0c59a4f9181e2003c0d481cd166a2c8c579884b097a3e42400c6530c1a569c09c87ff10021a427a4cf29143e1b44a868f490ec21d9c3e98fad2719287e79486df0da2287cafc95c91cda57ec25395f12c0a1c947369601106a581c3b195bb00660abcafe95d3281e1834a6885a6ac0f1f7401956059cda580441c87032b76312aafed5e5004e0b5401955f19e521b4450f95f92b921c94736834d2bf6129cb009605116657c401695a72bf95816329860d2b4e57c63819534a97f569c073875d297d57be329860f02721a42ae4d5f9143e3ca4368834d0e76490c25396012b9257bc4598231283a211c89d860d0b7e169c08d80271d6e0b7c1c98462a277539c7e98e1c846344ec1188466abdf5804ae495ef0c1a193c423941cabdf539caa455c9a24a00b4af795f12b921f9445988470c1a1d8c41c813f034a097c16f8466ac0701b48085601abea2cd2892c50922490b5612782d5052157f65218467027e1832afcd5fd2bf157fe84d8032abfb3ca436895e8ab6f210c736950d1e9257843b38307134a56dc0a4860eabf3287c79486df2bee1cea891c50922453f167e28838abef0bf41ba8322943f3ca43688a1f2bf239b4afb95fbaa1a3eb4af055f9943e3ca436892432bef129c5df55d5966a18ec9a1c84b145a2c8c57984bd2009490ea8684a91e921d843b395d100460024aea802f0fc92ace3688838943f490c1e58f290da24d0c392919910721c0c3b1823f2bea2acc5418b33165a2b2454d88770596287aafacb372be72adcafa8b30aa8f40441cd5343a912490c79486df0da21afc25491992be652241e5873f1072211caf8954700d20c9c2d3835b0b7e183408c83ff04ce2cd44258a2f182a2cdc74493431112222c292862f11c2280c3c68ab72beb2b347dd8a9eaa8f45e484d9546abe75224ae795ef233220e4aa3884700d2425aa77c60d29de173aaf8c02f2b92196c30652439e521b4492195e990863f8a921d2431e521b7caf4873aabdf573c32995c90c1957a65df954d0a5256baae7c5090ca21822aa3d547271a003aaa3c7632496551a921cf291b520bf4a448f290dbe1b44254873b2a9a56bc08f80690a120ffc14095cf24851fde41383ab2bd2100c2c48aba84e71fdc13987f0853f0ebc1d5829f04913db64628f6cabdb28d44fa8cfaabd712f467d55e987560ebc206840f048a2d4aaf3cad719c62b3a8b9c11f22e55796075800ea6872c1c5548abf26862a42af1cae50c522b3aaf0d50d2bbf574401953dda7ba06caae1d5c31519577664c810f1b11576e0419084aa4b3fa4ad74f299e52549439a55c388062ae2a92d5c31e525492aecc39b1445575e1c38326abab03dc9c685590c1d574eae885032b761d8c12795b0aba31d841598766ab9f)) (q (ReplayFast.packedGroup 6 0x477c6ef8fe90e72005ca888fad0ca2003c17f81b90066095c0f282db07820c741194ddf8e6a1356034807109530bfc25382eda38a009c0f8d571078103261a680f11bbe0bfc4b591f903e2517c25684a90da21b7c011802524420e9c26a87230e421c942f585ef05da52fc45a800f05fe032434886512b09032606180c92771135607882ff069a377c0f884ad0da20e9c4b584d50bd61cb4a3894ce874f0e9c30444d583e212b436f80f1069a377c8fc82ff09aa219c2f48dec89ab0d340788ddf23f207c425686df0da2517c26a9471001e0bfca6985ef2ada52fca658f90aadb0ca40638322a997194433d94ca9f23534c17f860f077206a40e6940e89ab534c26a91f905fe1cecab6800f297e1f7cac68f9083e307c425655a1961a18a456c558585fe1adc01981f304ae561415d5587a2a600caa92cbb1169a33d2a65c0331efa3acc154881ea97f03cc329860e9f233df40f2803283e303c41a68ddf23f20bfc36886df03e21cb439187311ea6008c79483cb1d0247e44b5956d1f2151f66128379143e56827c8d4bb166e2c8c5988a87159a2cac92687bf1c1907c636f80f1069a377c8fc896b05fe07c479784a9004614b491094bf0dbe3cbc45a86d101e247e434595ef0ca220e4385800f1efb532c01941f18dbe1b44078834d1bbe47e44b582ff09163e4439784a900460094296922103e251c47be86090cb251f43f38eb3001d51f645b942528fa207ca92800ea8e347e4ab641f181e20bfc1a68ddf23f21b7c36894d30c121944329800f0066095c0d481f128e1488617f83df209e4882a92c2a903513e46078896b0dbe0d346ef91f905fe122c39d84a91c42008c2968f91297f55b4a314f91916a52fc345905d0c764a6402a8f90a4871d84ae887e49bbf0bfc29484af238a1b7c1e08d612a5203d438e825129d103c60788ddf112a218444d90830a525804afd4ddfa48603c4afd8ddf1fd212ac0118de50e5658042d188672926288aa55ca1f0145377e07895fb2486377ca924e8f80623a3a6efcfe92b0e008c6f287331bbe0e2cb0085a310b652ac1934ddf804a3fa4a4496010b46219c6ef5525aa4a03c4afd92431fd212ac01180252c02176442d86090c223eb47488e9d0cc60024ae68d4eac0b097c3b25601ab5e169aafec1f706a1549607895fb0bc6169c9219524abf7490c256527596322cdc5918b3115c22c3434c8e8924e9490e07886d10e5a1c8c39892432bfa50a444d94f7255e21841e585a70096003c18395faabfb490c07886df0da23d4ca868023112a3794a7b55fb956e2c8c5988a87159a274454f55f9ab5e50b46e995ed805e539a921d243094e03c436f95ed07162efc8cc8322abe32b1454b8b1b13a229fa6b1d5d1224a358aaf6c0f10da21cb439195b72bc31cc4aeacb372ba72adc5918b31150e2b348398a9eab6f20fc6d2524381e21c8c39686df0da23d4c921950d0da256daadfc5e9217556de0118de5296a1cc43918839107a20fc30555b5969a1b12aa8c66f1f9e24f2a80c2fd06f2548ca55c839033a288aa17d5e315e12c1e5978629160d3ca61948323072201ca6f2c6111f5a36aa4e4cbf31a4524c6420941c923b3a24445466f83ae37922e5cb2115e22cbc6c68b0a86af024c01942319116221c6f4876f156224f456340f19e5203c444a889b04621c843378f29046203c444a889b10fe22a42e587250e420f2c245950d0952144c59a94d30cce1bb42fa8ab716622b845438acd15e620041b582cb10960d5caee8a35147218dc46688d1138a2724a0590ad087a24c448e8407080a078c009816484632cd479480f1112a226c11885cb0dbe1b44245950d0cde1cbc3d58b23150e2c34566919906d619a495f95af153e52bca178b5e8cd32b844258a2d191a28d44c98af310020d5c25e86688cdf0fd445d43a78b7e20e2118c2311e5203c444a889b114a172ca8694d31aa508c61188f290e4203c444a889b0da20d341d388bb29420fdc29493270ec21d9c0d29584874f226c1e5889511520e9c2e5c4a721050e9e736950d2b6e57843b38653047e183c06a83a684633ca407886d104621cbc92184a708a3420c44d4231912a226c368873b1d1614a484140f19e52122c07885cb04621c8439784510cde44eca808ab7166a2cdc5918a87153e2c34a09836503ae0bc44258a6b16be28bc51a8013277e103c2068c15119a264c999821309ce2d447ff826f0aca236a89dcb3516562c8c5438a9f15e61a841b284bd295519be79486df2276122ca8694d3296a2cd48cc866ea95757b4428513b9e5208c422887210e5e03c4783d4b50c172adc5958b23150e2a7c40082f103ae1a849b7891e88a33ca407885cb08a20d3436f82310e421cbc3059501094e527ca5a8ab7166a2cac59b8b23150e2c3456694130d420f441b58a6b109639ac0b08013145e28d451b8a390ef61df460a899313ea241c4688fff266650f405b923d1f15182e254860b0c9e19642698023108a0bf4783837706e617cca4485d3013a5542783c2fd108a3c1c953466f966e2b845868629109628bc5f98c150b4252ac445460b8952008ca8688450c16183c9698dab0baa0d64269803103f5114679482310e421cbc07886df09161144253913b293e2cd4a5a8ab7166e2c8c5438af3161a503c56684bd10960f441b58a2f146a28e460a899311a2) (ReplayFast.packedGroup 6 0x3f5441c561f83920704b0ec02709fe003ab0dc1c90dd158661c58a22ac2f00cc0798612ac2b2c3487e8b30ac2720f42ea561190b62154347560fa9da212c5178965156e52bc1d5560d8ad62b4ab05c80117ad58268e282ff1e514b9e41e92e6ac0f142c00755fbaa520bfc13f95eeab6b1a6464054f3a9e62b32abdc6a10df153ce1e88ab6a1d31c8c2584df18e5a12c26f6cb311b2f2c8c5438b2b159a2a7c55b94d5172e19ba60ccc83097a365a5a6c2b3055e45ba559c0bf08c10d364228da485a72d3490242659832212a064c0c9001611fc2408265069a0b4c3044a2b8bce477a3efc5e305ad0d3644d88950c223eb4a7b83b722f10b4e1698ded019211fc240958d04ca0d3455987df1be253ca3efcab321d211fc3ef802d14551f7e559864f0c761f7aa90c38b06452ace2528ab3094a178cabd50e9a5be2c1ca9090e929e752d4a79545b8cb2516a874c00d0e621c8c0fd90e924b720fc92d5521a5be12945594b078ab21f8a559c48b2a4255ea169cb07019211fc30880ed1bda1204ac68265069a2acc16995b11be31c8ca674ab388fe3eb401985591566120423e800d09161294ac48df0ab6352eca7954bd952218a45464ab3a97643a4182883f156653ca874c48108fa003487494ce9be343a46f8547d85fe0f7c1c594cc960f032423f8fad0ca200cc240958d069a0994327861101da37b431d82d3160e1caca824b078c9e18ec240848b0fbe5624ac894bc8fbf1c8ca8242d38902122c25284a1004e56c439582d30fbe51f458355b18e6e564641d94f0a99b0f0415384629bdb0994ac88deca93b0b742334ded84ca0d34064800b08fe1204ac694cd293a1c9c399872d29ba122cb0085e70bb23a146f6549d84ca5274ac8c89f11295276132872d293a032423f84812b1a533439394dca93b0324132847f0902563439387330e5a122cac495910bce1764a4e5591819211fc24082652b12563439387330e5a122caa191df2939550e41e94f185fe20e2a66c265115622540648265299a11fc329872d1456178cb0054cd8192194c328803304ca22ac23f861101da53341a684812ba21c9c396848b05fe5642132c0c908fe0994304547985ca0dec23053838d3656d467a42d7a7061a32132c0c908fe002c16b82650c223eb4a7853af86ca2a329c3cc8d15e62c8c86ac80119c50996245834d01920b5c23f84812b1a0994a364fa590863e92469cab7166e51e41e88acc85770b740194265801611fc3088e9d1f5a45e431d848108fa1b7c252826505761c94ad88611022a0084ad788d31082534c459846721aa4ebc38f48d3966a2bcc400884b1b520cac1c48a2d06832a7c4698a6a8577533c3278dac84cb129436f800d001611fc3088e9d0042099408a8fad22f256bc24587210e5e4e1c01982bb0682534c55b8b35166e2b845868acd150e0f441b58d6a868352d4aa1860a85771cbc39082dd08ce11843ff82bb03fa0d1c1a08ab29aa3213451789e529d50b5e4b582d696e3226c2508b7085af032423f84812b1a18447d682d71aa157be8e283c09aa3122c076946d069a1294251802705fe47141e0824d1aa200caaefd4d3299d349eaef8d271095577e56c8b1b15d657362bf8ce2960f09345838290967f2cfc1b0836514e1533615394cca9af152c2ac881e85af032423f86111f5a0b5c064847f09025634a6b5591a8fa0f02a66c24d0566533401342d781da122c36f84a50946009c9c38033049a0b5c8e28290ab1b3eb489295deaae31f943918fe8877f1d9c1df88389b5f20dc3038dae9c4f0c2c7134b6dab0a181c0788b6d0792095412d8027023e003cab894e4a8c7490c30383c301e220d4a3155858c220ee43b340f1861603c2ab8c14900a555b67598032a997079415d547d879651e658c8b2b2a4a2cda9c3c659270d4d8e304860d0a524d8aa38c0f30791518e007945f861a20e2910c84b17d634227c8c5550ab21c7a128c25103513546328946297af2c8c5438af3153e2b348448a6a960f087415d44d591622f5a0f8cb0715b503c612e83c88193032407882ff03e213546a885a310ce216c7f48327107247e40ce800e9aa303c406481f105fe169c0348ddf0192169c03491df01e207c426a82ff069a3fa4a8886111f2235440074f91907a1964269947d209a174a6a8c1f1091603c4064896b09aa35448ef834d0b4e3fa48628df10e6601a4a558ded984a52726a8c0f1019207c417f85e30b4e01a46a88ddfa926003a6a8c0c903e2178c2d3806900e20d34aaf80f109aa122c7f484ab2a223eb4a69852d0ca2003c4b582ff218a00cc12b83c107be417445594f889ab0bfc36886df094e20e442e91c689530bfc1ef949883e3032407881f10b4613547f491f912d612a226ac6df05db129ca9441f18192169c26a834d01e225ac0f882ed00d23fa4254c48b28f2003a176c07105fe1b7c25387210e4a36a48e391c5004e354445983c11ac209f4ac841f18192169c034800f01e20324245834d12d6169c038806903e20bb4294947885db0bfc17641f189520bfc36886df094e3ad48e281f0895312a439a44d58192169c034807123be03c41a684d51bbe37b47f484ab2a223eb4296800f0ca25614019881505ba41726f6c34d01e203246ef85a709aa01a47f4873d2a223eb4328800f05fe1adc0dc81e91ef9377e2d384d500d2))) (q (q (ReplayFast.packedGroup 6 0x1b6c59586a1287a225444d8813210614cc28984ff247a56047c98af31a0e07041908c83001e16ac3e4803515c219a49c3848d259d48f61e58377063a29ac2d5801302c2277c57093331ec610dc05b82c5247958e614587990d5a07048418503264d57d617e837307ea0c8c36e889aa40f13a49038a2e94db2a64536940b1515542e329860ca81f1ab48bbc6e9039207049938f9b0a06420a720c0d52c1d0e9e3d19176825b1b6c1d3812d166a2adc59b8b3110ee542ca0781c705fa0dd4afb909307962cac4648e40aa1704b41d38b350db657d4a07950b0d5a071c1c386e921261e6c8cc95490a1656baa85d5f5166e2adc43b8b3116462cac92687bf0d42071c1c3950b0e9213a44648e410796577ead7832aaa17553c4ff540f825a1cea9d5c6330c62236289dc079210938361e88e0ca2231abc358950ea127071c35690570dd14156047800e9f270bf4374832710661abc358950a9e1f1b7482a4b9180d60caa5afc6a30de926163b58b9091af235c7c94333897a0ccc70748fba3d21822096c3a70db61cbc09686ad0f222c8c59a8ab7150e1ba40d581c903824c9c281850b004e4664007874301d60194570883900a601d447d834d15e612f487048fb80ea2cd45918a9f108e0bc40eb8365012231140098a6a91d7361c007474380e216aa0d6c8c7134606b2168c13305a1127e3529092873f0dbc009807d10a228b451b8c8d120e16ec168c12b016d06b627184e50a3615b2096c3a7296a1cbc3f48b23166a2adc59b8b2b150e06b424f940f15e607544258a2f146a28b451b8c1512ca23344fa8c8d120e320c3e4839f05a2247444485250efa1d0c1d483ad105e04140968d7c85a32bcc25e82fd07960f4c1e883d5159a0dcc19183250356072402a82d111d629ac8478ae1100243840998ce291d701f462142d1959a2d4401588db12a2144c16893ab1d7629aa1cfcc1515e607540e68ab708020e7c48e88890a4a1df4475807502620d3c5a8835b06ee236c535810f021632c2475c4bd0b7241046ff858b026a3c3a1cfc401039a2bcc17e83cb07a20e7c566910906e620042c4858b069e0c948478f0f008e048c051449f85fa2c8c350872f150e2adc3f486bf108a56046d2835b06e60ddc35786b1109a2b34535800f145e28d451c83d1002600d404e8c15132627d44688e6b123a50f4292877d11d61f2424f843702aa056c473449f908a1004203931916a2231c0e6898511b6268c37c923b0c5e444425b849e91d71a84a5386f5039a12ec25b83591e1e100490441ad96462cac3508a87166e2cd489d8a9f0b5e0bc41b281d716be2134207840d080628bc51a8a2d221223344fa8b5d294e33ec19d87c9096e0104a23802b11d223044a888fb048a23ac0d6808905a23cd2ac0c2fd108a369435786b10da6542ca0d46db8db603221d3c37d074e53963cd909501da0bfc8e28e65078d349e20b8032874f349c1be86cf2b020bfc693837d0dba1b6c367873b29ca1edc29583a72bbe36b21d3c5a510720e9c42354e585fe009401093b707ce0a0ca94835b071a2db40398839108e58e4a728b34ac7316fc2d254e5a976214c5179639166d518e4258a2f182a222459b53e987c20a0c1e0520793fa1d22693c37d0dba1b3c3c8872f0f4a1ecc0768d2726fe481c86a82ff16ae397c20b80330cb244ea86ac30527d1349ea5d92070c7654a48e3807100d60e6c6dd8b3521aa349a980cae10c522c32903c0ed0c193a86a728b8a86fb25ac1be4b6d861a481a1bec0c906fa3a84356964128c6448c9808b6cac8747141e15301a96e4c02b20c6ad0616431412e963b0a0614243b181bf004e1f9407694b701e1518eb1f930896db448c921850b0a062db4a31563f8a1612243b08557248558ee862825d035214243b182b70fc93a861be94bb166a2cdcb1d86af0d62003c6508b2316561a8492689fd1d4213a48fc563d8222145c836563b81921ba40e3873aac732c8c59586a1249a27f4b118ea0ac3b183430480ed2c3958de306860901da13fc013562389d2182222bc68b08ae1a321bec0c906fa1ab44c18e3500662c8c59a96230c76194c32d8af3109628b46468ce32c662002b11c6ad130638d4019919f81e61832860c38927553c2e2bf8d7c9c6b1f548604e2fa96e38d2349c5df0d25260e28487d30ec10df63978a87166a2cac59196230c7652ec06490d5130644ec579940f097a37fc0e6884b00ea28b464690051f9a338c3e4858b1e1e049c03e813114d60df4566836b18760ddc1e591ac86fb10541be49838b262c8c3508b37150e2cd431d87e90d7e193c32c865b161a00cc149884b146a28dc61e88cd132627d44ee8dfd1e1638bc54f836503ae33eca5385430f7a4d7c5358013277e260c109855d057a09bc40f88db116e253c21682d09c5f0c144228dbb083e1abc358800f01ea38bc98c50d5966a2c8c31d884b145a32348cf90d515e5467e5918a870d422b8459a884b146a27d4a1e8a3713ba28bc60a8c3d166e18ec1ce864f161a37f478586291116221c339877d233e05649b55635882e5272b19c5a50b5601bc2f85631839254a29f2c84527ca3f52b17c8e5129a0b42b16c2af069d58ae6b083c705620982b14c489001d589e5918a87153e29acb12c1d7277d588e5c580c92c460bfcb105623971620cc374961f8c121834076961eac43) (ReplayFast.packedGroup 6 0x3524b1c8bd181ee18323ffc9ff166e0a640968b1916461a6459a8ae117a22c34314884b145e2fcc60a87ff12392f46570812d16320a6439c849b166a22c4591869929962e1451a885129c62efcb2285750d2213540bd817308862f444228609279213ec01954e385320e1c17288b1166a5974b32966108c605e45358367153e106c01995cf2d1e536601381c3293d532e5708b1909363394a6c876b2c8a598c5df802702f25992a3dd33d11b1507e5708af31002545a3ffc3cb0e720e1c3ff533d9e3a507c45e52e38966316a945c7952cb544ee757800e93ff2cdc14c812d05fe0f7cb4f8ea316322c8c34c8b350e720e1c93783228fff4a2c68e4669825a1ce21f6c1cb033a0664b2c4299825a2c6459189ff25c60fb41e58acd166a40ac84183fb07fa2c343d4933d01924664334860d0b5658e4969805500de539c18e800f14d6048c987818510960db40b08a35146e28e44fa890711a202cc21e8437053252bc1a78353039a211462d913b15e519a697189ff210604b458c8b230d320fb43d480c9112a204c29983fd07f64cf48cc968720562c341e58b3515c21ce48f4849b1a3a19a40d594ef0c1a17cc06a92d32532175402a8845193220bcb0743ed93fe4b8c1f783ed267a2e2c0078b73025a1834304842507720ed4079873909f61ffc40a94cb00654b8e4ff8bf79132202444d4b1f92d620248d449ff959a04b458c8b3516462cdcb4e8a4513fe0f2c67a8b2b17ee3a24a448b1f11121dac90c860901924664a3d85ab2c721ef43ae875b00de0c840078a6b03520db40e68bec84a30c2c1284bf7966e0f2c67a8b2b17ee0a3c9d14bf7966e0f2c67a8b2b24322e2c007919f2cd127feb4e8a45166e2b3409689ff156e488c3b58ea3163e200e30485030c1a4864064947b10061d742d5963929c61c7258fc12d16322cdc566969d148a2adc911878b0f120f44744896716461a6459a85f515c248ec46c88dd121624ac39c82031a3a06cc070c00105ee06241d483af080e03824ffc12d16322c8c34c969d148a27fc59b8acd166a0e74b4f94831d462cacb4d888907ae044417f8b1f1012202c3dc8bf715c2183430480f309d214ac5d4874d004e1f2c146832306520d6c037884d02fa28bc34889e5161a481431692e297ef2cdc7518b190d322fda58fc12d2d365a745228b371d46520c4448111159a0f5c595839d13fe2c645918699166a0324b508609163e13a45868ba90e9a345431687cb25c706249714b1f8b2604b458c8b230d322cd42fa86672abe18d4535939b0a4214741b68b1f1a055a8658c869915c22cdc7518b1917ef2fdc59a569f97164864007825d0616389c1e3814301da396cb34569daa9e2cd2b4dcb37166a520c7518cdcad3359a4019800f04b62db2b4bc30b078d5a56153881ead270ac41e152eb85ba1f54975542786e60bf401286090aa652cc14691c0a493257c19e4dd1a49222546238dd10232509ab48d2d30ba95a3e172838708c65a3c2958608ad1f15d4064853329663e9c27d87e6ad1b4dfc20b8466ad1700240395689870e070c11956878f26032422891a710265902b42c84506f65a0e94187e1001d5a064529248acff2db40075283860e4a0ab3ec50b20f63abab3dd37f26c959e62a1853b261559de681882b1fc159c61709670aceb0b941c388b12ce72efc23156458aea5912b38c38707e222c423156558f2e5952b37c3e703860bfc191566da7b218343048503004e039c075966b801e59a635d89832ccf599c019528983564a229ecc00d0d724f62b33c7d52b7559964588c069d5f1ae428584891a3e3aba0dbc1b704a60a42b31c1c3004a2efcb2e82d5264959861c9817b08d5597e35c850b141559764588173180d556eaad8aa2acb7140c8625659a60e140c3b3565781da184a983c2ff260e009ab2ac3e705c209540e18290aca703d41868b8b18460f2432d825b00653b1635d830b1d89536e12994daa23f211488f565185fe47149b2547b8c1a4864b1c85ab2b4e51eab27c063001d593690786c6ac9728dc4ee8a2f13ca058493186770a3638fab22c7950192591250cc6b91431592629286c4ac8f095401356458f2a5902923ca3911a228bc60a83d9248e222ab20c5030a65487e162921e9a93122c6a480c8a51b09fc94650cb8c66432c4455623893a1e2436255f582be19da815c8a5205556064f28c1524b1528e452889ca81f04e408a817ca76f27f4b118ba8a737175c2d252079eaa0d4a720c025276d32d62ba8026874f4e6ca4495f686fb0dac1b68a4e825b04b436d837d025a0e9c65a88a9161a1eac5988b3516461b6c59587bf07ea39041c381c7064615ac41b86e90ed645de3f8954f1429390609683a72bea1eaca5143a7825a1b6c1d3837d8d5a1e641be9176874f0e9c5988b35164604b436d8b2b0f7e1a84a0781c72b0253b4720876b183e0ff444c8d531176534c903884a9c832cd444d86e90796225445d8d531c82534c32791e927c958e603485aa9c832adc54f82f11aa6193c720860cab03503c0e383a716622c8c59587bf166a04b41f582ff2bee2ce46a98b35025a0df43b58c1f20e203b42b5860d0c9e2c32a07c73b074f2cd409686db0f460df4a0783a6a47b58e47cd43a796461cbc5438acd156e0dac1d38b0d10a628b45ae866f153e28e44688a37120e28d44fa89930f46)) (q (ReplayFast.packedGroup 6 0x2a5447dc8fb107a51543064a959d1a0bf4a80883923961ae4a8e444b88962024064812d115621842d28c0088972c8c59b913f089604b43968dd7296a1ccc58c8b2b1d46519c5798b0d156e2a1c54a883f1dda0de417e8a6b144a5604b2c897313e22b346838369284e3e2a54ac4bd150e2a7c6b28a9505e227c44fa8499091e247c4f28c150b163ffc8ae5659871620fc77682fd2b0227c468381cd179e44e4829561999024edc4f8546791f64e7a307cacd172e2a7a07bceed0c1e52ac07b81431849509e0e6840120a544fe096872d08965372669cf13254d3006096872d29b9202e5708b190936519a225c12d0896178c34585a510160322469c49b07a25492225c12d0e5a112c58c88d315c12c6e89f898e91a7126c4694a959762278c5e48d648fbf002c050444b825a1ccc39696ad08961f7c5798dd7296a30045878b1b15ae2c8454a849b0eea15fc41f837f202622fc177805506a60d4466996188fbf18342f187df2cb2169a600d4b518020dfc25e883f1bae2b842bf8f07a46642342dc81cd136e0d44177897e889704b439996ad1e0e112ca138af2ad5b20f4b55c5dd2b3323ec2e654279eaa3002783c72d2a22581a600c5af1e0d112e600952b0ae61a440bc844b284e009a600c4fb0c112a566eb94b5155a2c6c54a8b2095d3300468b4a95961e2b5c5748a950eea126c1789598ad5315d45df56a780fe0d8c19d495385e221dc1e892230806254ab52c5530a1d30ae2d58743183e30ac44d56a3958e2a643378a80ad43071caa6569f9c02226a4a3c02f0016141407b8612852b0a2c08c8026824b10d421b8295024a251ab4ec4512d37140c3b056498a425922b4cc1c32bed57c66f495f0ac53155c2a99628ad1f09fc5b145b58d461a9446090851f0216d2ad0c6ad2b41424e1c390929d3f1a8474f56878a12282a513c509144d5a0e5b5828107fd59f609e814701a159b61c3966b83720caaa96c3872a59598e08683daacc30b7c23052cf891a4b3c37c4b978cde2e5c67d565d8b4a16ac03685f093071ab44c156598272539ab07c11907fd581e30685ab0286539aad0c76322ea1ba24b1ce5b1305040634c88770c52222c52289e72c4628fc4b189ad09362f1c66c859b0b421e2c417858307560ea4080818928f528a65168b5d146a27d4517836503ae0bc4514558d8ef2270aa99c6f906622482a97d4b52a5e4d0ca3795a10eea488c55c9345157d545e0bc8690aa0f1ae4285958c9b6703d46d98b6ca9df1d8c41b83c8a9c720d419254c3906a01aca6154cb871a034c117832aa85f2bc4a178abb127a2a92a42c091001d3f663e387eb1fb22d42a36c25522762d8c0075443824e05921fcce7307f149ee44c889507d6420c298852b24b356bc2d54b7596ea22626bfc361081635fa89dc25516d93abe157819f040139960a486629bff0fd4191832b06020fd444d879f16b21e845fb80651ba3581cad74bf781da399498342998eb206a2096c12d05321cd25e8c4191a4d2c7e319927a94072114b41481584ba06a23ffc6bb035119a608d811d064916fe5298a55127a29a214cc5bf0f5616fc5018bf71ba2202406485ab114a205433482990ffe0c84b1c84512c6601bc18e95af0cb2196c00b823309fe00cc0f2800e940704b458c8b230d3219a459a8ae1053216fc8158b0d109628bc4f28ce50fd221fc31d8a3713ba3c6c68e8277159a46244708a030f1e1cfc46e892b11b2242c4b282030bea1ffc0d98ab729da03841e58bf68fff2c7c2dfc299025a2c645918699166a2cdc3348bd1161a212c5178a3513ca2fcc60a89f51a9216fc6ff8ae11d5e3a241728b3516321a641c3963326be16ac32c865b002e01c475b87ff1d46345444481ab079608cc62a8c768fff16ac0388e5b0ffd3abe59a8b1916461a6459b8b0d109628bc5f98c151bfe2b8451a89f513ca1a641c382ff18f24964b1c8ec3037244ec5954dff8c52126c68e8b81111616840d583cb00aa510a2dfc12d16322cdc5918699166a2f444258a2f13ca340c6a48a3713ba28d44fa8c15053218ec5668dff0b7e2adc911876b1d461ffeb1985ab2c72196c03887fe8b7f04b458c829917a22cd44258a2f16461a644f28d490b7d387e40f8f8d0ec916fe58c863b166a212c5178a3713ba2cdc34c89e51a062b346ff9633163218ec59a8b0d109628bc51b89dd166e1a644f28d031bfe241c51a89f526be29ac1b681610cea16942d596390b7e015405c84df28da59f4a994dff982a2fcc59a8b0d166e2b8431491890936314c84c88dd290a1684479858500b52f4633482990ca2194c01982db1646193c57984bd166a18ec0968b190d3237fc4258a2f145a279464690051a92338c3de880115e6557c2d28a6b002e541c03f876b153e0dd470f49ff8cb2196cb4c47ff9d5e59aa14cc2990f561ffa401c8a7113a11ac0ba8c468fff04b458c8b230d322cd45e88669109628bc4f28d49182a1ffc4ff8b3705320e1c2d5963300e2532c92c8b2b1cb6200c1f8966ca99720d46f2860d23d25a42401ce5b10052f463ff89ff053204b459a87391162532c5df83f30aea1a440b98bd12a2258e270fcb230d3228bc51a89e513ea1b1c70f8d06a99722c4aaf8a6b070e0b94b2e966508c605e4a658b85146a21441b38a9f05fa106cae083250066009ca7384fb0c1d532e58c8b230d32) (ReplayFast.packedGroup 6 0x172ab07ca4b11a24b42aa8cab92b865ad4546410182022c8aa26d27710563702080cb3702023a2459893c3163143c62f0886e82032c8c5868b3702025af487852f5873229aa878c379071e2b8455b8629159a2a7caa88a8682032c3459196bd21e2040214ad6bf064a0c9ca448294a1e303dc41e886f0bc243c447d4101966e5b04b5e8100a1e30bf430688392d7e506c19295010386583a080cae11d122adc5668b1915e6200487883d10d3212f408084011e0d247e2bf8699123e2e1424d95b5289a1b143de92f4ad872cdcb60c62915c15af645680f717b20e2c41e88710c1a18242f696bd177e140c295852709f6206441182ad0fcd5afe024811700e55af6a7180c329ce050c23256bb87a20402b5cc2ef105e5ade5c98324ad6b0d7c7c556b38d32126c80f50f1966e3a245668b19153e200449e869905e2427a07bc12d01ee43c45dd88610b4e18342d2811701922d64afc4dc7897a15ac6e350f181ee04b4b1f90f0ad6302748e5563faaae1cb439886db2b7e331c42a8ded0f32507a663c899198e420aadfc6db107e52a280fd01f0b3543c607b812d2c8243c4adf963f16463f6eae38fdaa1e343c45914fdb96321a64579880115c22b345868a9f295e126c25e856b1b163f6c4c7898d132e27945e488d10d8a341c37a832f241958fe47d812ca1e304b407b95bf21e258fcb20c8a1084958fe3698dd716322cacb03c76d2ba72b848fa8b0ca1e3574cb038b1901ee04b41c7869905fa20045708c6321e2420ab0cd64108a1581e096883f01ee56644308424aba704b407b94ab0e6d571e4518c66a91f0a349a5948f064556fe09680f7166252ae44f9390a9531cc41bc86cf1b49523e025807281ef03dc5915233880248ca7f1d4cf0d5a48647f154679ed232029e2c9ad0b414f0e5708b0d0d3249da7f3cfe7163141ce15a8200a0a727e458c4f99805e571a4a3c6991631182e8f4961288972ac45768b251502523c54c8ac70d422e5a07bc12d128e1cc407b844b0c16216e1c595d48c17251c36d860b025a216c22589470c161b6c09680f70e624ad459b8f932c7216942d5860d2c0e21842f38e1d001e1abc41c831708ca574a7c9c6b10cbd39060e4941b26961ba24a3c12d0c16112c4a394671bae2c645958b3716622bcc3699618928f544409694670e86251cb1c800f1d1a216e42d85a4928f28644a384d68da71efc59540f78c1604b441f837905fa3e6436d87310e861b3c72080271e3258e42d288610bce03dc1ff83230382472c00784ff295503de17e83791c8216942f396391e321d0c01386d303821ba429580f68da70bf41bc883f2396414c05146cf8da61b3c7c94f99825a182c2258f98a0a70bf441f802d083a07ec8294f999f321ec40649073166d4ad62f185a4a0e73c646eb8b1916562cc457987bf2c313e6617e883f1d1a3a1ca888cd3ac72003a42eca79152241cc55f460b8c1621740968f990e62112c6698b31299e42f46cb4cd3825a182c41e885d1f321cc4225837905fa3c4c66992b50392472c04e94cf1e260bf41bc883d217a1774a5493c527860c92843cbbf0cd21192639cc730de9182e59b885d296a04b47cc87310896421c30555a190aa216c30494f98d16537e2a385270af1421ea5a883f06f20bf4a678b31156e20045798a871656493425e87bf1d0638344fb8acd129656fc2dc92b500ea472a42ec12d1f32421c42e8b36a10f1ab441e921928392176096844b1f3249d439886db10ba507c84a908724324ce4b05919907163c3aa13c30125694ce61c885e900d605dca2550879f32112c09686db10ba507c36e90950f3649d43988b3110022bcc5438b0d153e574c2b5838b177e421c195806b14d5217609692750d5a1cc400c86db106a217442d92191c823c3c37481c1264e14242819339004e00b4007866900ca03ac8f180a500a5507e35686e92c7e23ae0e088eaa6731f94ad052758d5a56da669c83d06f2334a7cccf99163144fea8e8a229f3304b42258f992d5a3f9493a4287850a0a1c1944f99966e2c647cc844b1fcf2b8424d94f89f332c642258ab71f3227e6598877f15c227e45664f07907e3c1a7ccc44b156e04b47cc913f1d121a64598877f15c2200454f849b1fcd44fe41f82fd1d1a20e435c800f21e2527ca9681c300ca009a878c5030c11437699c88869f33112c39b4c0182e600ca2e5cb0b15e215fc34c8b2f093612f42b592c70b96371c3218645131e26344f28bc9178e1b14ada82771f3127e6a6f8da28c1f06ac02a952288972c8c225812d0e6600643968ab70c1e519c57984bd15e62a1c7768a9f21e2359417881d714d627e41b1807f21b9183e096872d08962cdc7448ab70e663004b2296ad15e612f44008ae116321a645438eed284e183a600c12d15c22cdc58686290e5a2adc3998c01159a44fc522893ca27f2b8458686291632126c54389ad12b2521c2d0866f107a0154a808a9e980304b42258ae1166e2c34314872d1632126c34c8e89156e1ccc600913f153e0bc4a0f56af92e219ba878c06f0722179c87852498e9e01fc1b19249137d3bae2f48eeaa1570bc4855565992962492a13c38b177e4572944c17b0bd203448f1814708c9457624d8c6305de24844f189a9178e4a242cf4c6389360c9419180550356318a89fc7330e5a3bb641f8a9586f22a52600c83d0716))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d1a5b3c25d16cd41ae17f906a83b31a940ec52eb8d064baaa3ec41728f957ee01295faa94b164ca525455907a51527bec30b1ef950164219404a82f0034a0b543d8d4250f29d2c87527494cc60069330a5af185496b4f4b83ee3d2ab44c2df2d1157f642195fca92b0c04a4a5441906651024bdc6b712f550d61bd9434a633211498c51db85fa476ab20c44f18cd57c60fb8f469d631aec75854f586e653d2a68c55529a12d164218b44a7730c049dc531d80624c72819c6ab206545fe23f917e9877101c0ac8c3a9ebb1e647ae50c382b219ca0ecc7c703b21bda639c7c516a1260e3e581dd294d182e3c8898280a301446399641218620f474692190c121834007804d0c152a3e3568799151d430e63995f100a203dc5798ae116462c34598962116321a646e3862b0c4e12f4963849b1b16190c322898f131a27945e48bc70d8a341c86195b4ac431ab43cc923d0dc931ce07b96af18e658561c890f098e75abc05480512c42228445195f118d32bcc5918b2b159a2c3459887bf0d4212f4741856b2a0a31cc4f986430c8a2854b0a82cb058631a2b57d6c72d5e20f4306860911f6182c0268fd51b495abeb57883f2d8e03dc1bc82fd238620e430686af2d7e003ca91804d038e472ab57cab700a2588445194ed15e62c8c5358b2b159a200454f86a12d5d5b1eb63883d0c1a1824b5f88fb06f20bf4a809523107206e424386bcad8f5b1c41f837905fa183430488392d7e121c35e819d064d5b1e02896211bae228ca7696bd95e62adc5358acd10022a7cb57c2f110622a92b56c52b0f69581e6eb8b1916462cac59886d32c0d43c641e90f0ac4310940284dc796622b8458c8af316462c344008dc6a3eb1db48fa55f1abe20142737c8231cde15daaf8c89f084908c604e962080a308c4b568051071657c2b51c101156d57c659b805106f22adc1c7839106b62c8c080cacd161a29aca578a9f150e5abc7c54051846220f407b886b00a20402ae1c1c72bee3f8e22a823c90bb470c0e3823d04720b641004101966e2c3455b80f70462388c2f08ae10c522b34535893d1496234496896cd153d014645694cf046220f408080f70d5a486441c8bb70336003c028804f1846134cb094231820203dc118838b10ba22bc67f8c0d106620d47f18bbf0c12543429586e29fc70c9476ad6bf0c19217659b8af302023b5442e883f1fc555560e395f69a03162c68053878d5a36928e1c1c1238521761188e891daa10b45918ab7161a20045708b31153e4e1c1788ae1161a18a459194910c8619142b584bd10b94e1e178807f270e26dc6be53878c522fcc60a897f1a2e400435186a500ae22f276ad6bd046308c459b444b8bd23b52118c23101ee112c1bc82fd1eae5ad2225cab701ee040411893872aaa112caea555590022c8c7448a9f16563d2417896d6a70f03dc455923914a6005cb0592cf838e0e3c8e1823d04720b6c10052398bd20e444384f57907e17a491c4ed5873221c24e8c7b31eae1b8a225c6ad2da508c659b8b23156e2c3407b8101089622e45298ae11daa5b2c118444b956e03dc0809227089620fc1bc82fd10de17b45708b0d15e618a474480f7259e1abc358860d270e222c4e8800ea70f18a47448a452b8626b4b5c912d1a2e522408c848b00aa390401352cf8afe18a47449353159a2cac543893d097a1a845228a3f2b8626b44dc89f3270e0be48968bdb259d112e570844b1619489e3568791151f1b8c53ac6e52a1a07240e0932688973a243148ed5159a112c49e8a8f148a5b1c4ac87910cde41a453a4ed58d5a5b224e8c3cb00c20c92225c6291d122b3449e8a452d8e26b43c89227225908c607b823108962bb45478abb07a22744b698a74889718a443b844b158e2a2c25e90a70ad60bc4321864510bb21744ec8a450cee221c7ff8ff702c61e1476a485d8afe26b44dc89f31246345c2dc86a30d4a00dc5cc88c10df61f1c5a8444b8afe18a449e8a45148e29244d689591322285c4ee912d09161b9c37181c70ed65a8c25e856b1fc213946e187f90cee0b247ee42318c5221dcaaa8231089629140e389ad0dce122c896444b889621748fb95f0adaf1a8484f56d583822edab69c1c724322edab68d5d122ea1d9ab67c0eb00a55b3617e96b4ad9718a4566893d149623449688a9ead9318a474496c7127a2b32b63d5c32d8b0bc454f55c3948a200459586a1124554963508b2a8307048409e81829ed3570c5468ab914ae0d7c5698acf15722a3452b8aad9f1627e64b88aa482032cdc08080f7155a30444fc4eff89365492556cb19156e2ab45914cff915e17a477f4aad820227e445780f717c204044fc88af01ee5b1c1c5887093f32c6455b89f91645294e41f837910d527e652989f8954b0bc41af8cfe94a75b141c58101115603dc529883d154317744344a6f827605f2529d6c506f25b147b4948115120e445508aa5155a294c844838f14dd3da65918b192d8a0e4434c88771ed15b1e43b85e92d8d247e2bf8699123d5b16b628ab6964307344f28b2104715b1608080f711565b1443b8be116462c6407b8101115621c42f485dd2d8f1a647b450ab85ca08ec11e819704020adc15a88210d0e11a27b4c80115e629ac54f84bd2155247e7b4891ead8b040407b88ab10e217a443588352d6b0a543064b2183562f1a2e5cb210bc2) (ReplayFast.packedGroup 6 0x371c77681ff056a0adc7034dc79092202c17f906307ce0fa49ce8b6a8b97172c3148dc68b97172c58b43ed9092202c12b912304ba06e40de83ed260e14ac5da939d9d224e8a891c84910160bfcac1939d2ade448c191832907225afc1e38d6104b64c3c2145123a38a0f9c28195eb001e03d45d186132246490aab7c84910160bfcb7981cb251a0a34145956f07815bce424880b05fe070caf5800f01ea2e8c9d191230cc6490c72f96ef8a0647125d1cba30f7557ae28595eb0f7614c490c8fad2d7b3aa433155eb8a16358a9cec2ff07d6469c9ce832310b220e29cec2ff2bd6072c146956f273957ae0e18bf792d61e7c5fb5583907e3c7ca56ce87001d489e01180210f6d41d635682ff0382205212bc84910160bfc91396f30e5a5af4af596f504ae1ac47ea80f5295a41d43d381c907ce4c3cac18ea0a95b0bfc5c580f51d4e58ac18e805284af5be4b77800d03822ee401183e901da4c1c6b08257085200bc28794acaddf5be4b7796f6adf300840e48bb8adef471401380ed2c555bd6af592272de61cb4424880b23865bd4b7788330bda21bab77c7a52dde1b8ab7ac2ff238a471c19281c92d7e58aaaf5cae12de6212440596ed0f4a1cb41c891c3244e5af4b7194bb0afe2c8c5868b3716562a7c31486a11a5a27c4b7786eb038e57ac54356ef8a525bbab5ec72d1092202c1bc883f10de17b4396837923865624357883f05fe5bd40e396bd23955bd6396837923865b64a9e56f3a44e212440596e3299d5bc65918acd166e2cc45958a9f150e493436994d513de3492913c84910160bfc3569275244e1cb4b2b87911c6a1b940e096f12ca24714a9c84291cbe4c22b78c5032ddf128ca7e52279092202c17f86ad2dd249d454f96eb2ca21004b76922706b62c345918acd166229ac543807f03ae4e544b8833ca44f471417f91c7064a0724b5f9307004e01949138610addb0e44b7356eb8d5a1e6c2818d62add31cc41c79352adcf0bfc8e291c7064a07240358026adcb18a459b56e3adc25b8c5c6c3eb12d6307c3d687af01da4c1c617906b04ae2e3421456e3adc20fac1bc95bf238625ac60f80ed20d55b863cc896aadbf1ba406486e491af264c46b88e8adbb41d413056cd88120b0c21d56c5907e0c141a84b5f89862d7a74ac4bd1d295af60478fd4acaf1cb478346fd8a6e1bf2afad5f511b558fe16187f2ac2f142cb0b51a9913e46a2ab2c5092cae258a913c50b2ac9421e02886530ca244f41c588af0e5a21c4913867d0cf2421c16e846905722082843c7e70856421aaedc0852bb54ce659180510ca6194489e933915c144f61c588af107e409417e8f5506a219f489e8032a6734ce457952eb85ba1f54975846b177e591471e533980a2571cb2c863b0afe2c6454f86991e05251e2f491e291a72adc4698fdb128e2c8a7edc8a1198d34c63989068928f251c34b86a1165658fc93a95d5071e1cc4963906926a6005c84a88352671251e0288ae110022bccb2c863b128e34c441f93872a0934c6b2c8d30928f22ac396923914a63f6a469cb2300a218ec46994ab1142469ca8248d395e659644a388d2acb321dc59b48d391a6414e8298b3691a72b84455965923a63bb45668b371632234c59556598afe22ac5668a9f2d7a0bc491c897f0e66255c3378a869017202c59a52258c522fcc60a922522594b1e0e391c31f7d48f63cc923d2c421b6c3744fbf847a08e4154820092ab05841af8aa512aa4562783c6ad1f7d202e5918f0710165b3459b92c71e0e202c3508699163258fe396922716554dbe39692269017202c59152c7a58e0142405d5c7166e014440592c78c765244598480b956e22b4ae392c71eea474c776880b166d4b1e57995c7258e2cda843c72d115a0e2c5ec8819106a1e9484387b2a58f2b8443b857f00a218ec7818a9e9fb72a7cb2c8a6a9e070bc47814f0796462adc78386a10d323f6c58c963f2c422caa7edc0510c762b845798acd161a2cdc41283d10c52222c52289b92b993c1e5918ab715c23c1c57980511d1e37cc92d8c25039a01d42bf863b0b6e4dbc4dd4f0795e62c347ed8ae11e0e5b14963963f2c4237b2963c05115c23c1c31d8b19258e2cc2b6dca232db301840074fdb95c23c1cb628fdb071e0144747963f038e470c100823522fa0bac1918289106e41a27edcae11e0e5b147ed8b30ad8b5b140284d35936a34d45524d2d97e630544bf8d2d2d713c1e02894ab1d1e37ccb628b3706f221dc579857f097a3c1ab62c63b166e21dc5798d31ad8a34c2b2cc2f12cb226d2a30c8772446518444356d79a4a27bc6a153ff87024ffab69cb190f322caab66d5572302375a6f3c8211bce206ab65c6111a9e45e2b64ca6b136a2a7ab63c7bf23e95ac61cc8e1aad5f24347c245b5905616d28ddcff723754e5e1ce9396a95320fca545501907e54028dac36b2369416e450905a8da30024b5746cf8da21b3a9a3c3f3268d2d9e1858b66a74b16049d2497b908625ea98cc3092631476e1f491da937b22a44de47f7905e1fda7a8c7e91ea1453e3c5914ea37721dc8dd4bf797ee009a4d5c57f1355570e1b995c2a95336a4a544e0d90ee383282dc5e320b55abe18496b08d9f1aac36755718aa655c2a66c417299958ae17f962aa9c30504a70559dab3a16929d4c2ff27514b863ac92e0a69b075c9a653478042)) (q (ReplayFast.packedGroup 6 0x2c8c5708acd161a2cdcb5d8b1897f7308ca5582570da2014432d865917f649d4a6e82fd06f220f439691c31c4617048e5527584ae308c36880510cb2196c5fd92751dd92fee41e873317e217045fd52b18e66532a87ac2ff1e5203b4634496385fe20e47da800f01ea258c32d934f0066014c18e8c689b2f1ac49584c69ad260f1a609c6b90a16516c3ea90f493ff0f2c60946d193fe308c12b883d23520bfc41c86d118d2365ca5d8b2315c22b345868a87166e29aca6e8a9f0c5233140b080130d5e5af40eb863b0ce627644eb89031276305405c8211111601540d592c3879650aa789c82310320ab41734d9784ae20f417f8c2323520efc7da8e87247a196432d8b3716462b84586800f163200cc66c937104b61dac5b696ef0ec931a612b89ff107a308c8d485e1072221bc39694dd05fe3ed474396da8da320f417f88391e260de436892a7033a003c3579501251a5afc63449ff9b2e308c3998257107a46a45918ae1161a2cdca6e8b1919b21dac17f8bf1071e3a34a65956f247a3a1c2e08017001e27fc7df80f50642014a91ec2ff1d0e3a3441c8963001d3ed61858fb4a0a720f41c192cb28b5365e611873304ae365ca658017259d0efe41e86ad2cae1e44a868e35077e516c3094d97907a0e0c6dd92cb0d5e1ac400787e108423a82611cc232586414c6cb8b0d156e52bc5918acd16622a7c5438a6b2aba19ba6cbc2570bc2414c9618c23107a57545988d97072221bc39b86ad2479532e1cc90f0a0a74b0c6118257299656fc00b96c720a556fe45c883d2d62414e55b90531645532e96194cb2dc62c34adf9606adc7005cb63c731071e4b1aadfcc232b7e532c02892c30c762adca578b2315c22b345988a9f14d62c640b0835f05e2126c2b586990cea27644f089e712b2264446886c50672362c21b843b0f0201ec25d83cf230956fe3988a8ea997308c0288ea50c76095c41e85e1073243c48588e7f2c0e3a345918ae1161a2cc458c8699299627644f389911a92362c25985d314325212a65c56b0cea053cadf8b59112601aca6555bf81925862961c2571846014432d865925861704b728bcea5874b0c12b883d06f256fc39b886eab7f0de4adf8e22a5870e0cb6382571846014432d86592dc617842e0801725861cc4b034bfb97f65b9662a8c24a58700cc0f592c3069d5b8e1c196c704ae20f473f9606ad8f095c41e96c7152a095c6118051107a516c0f58e8d05fa2fec743950ead8f20f49c34c2398465b1ca6752cb860a107c96556c795c2308cb718dd716462c645868b312d8e2caab6bc4830c11308e12b883d05fe3a3463f88391d0e2fdc007965301ea258c611865b27ee00cc879825b16da47141f3850317461d92b5ec8fb04ad57ae156823a993f025c64f55858a6212c2ac1c28b1c5d3c4e1828f13070a3e1c32c93f696eb2dd444a53a1a7422dcaab7c83d060a36ec1c18e870d76003c3f080f5013a1084611953998aa0d526b1cc7f061a0c2c424c00f0a16202e3568d632a7218421a0c79926f9095e5798b2315c215fc12b838b1092202c17f83df0682551458c4e7d9cfa4a32aa2c69918c544ee4518e728683095c424880b1d020f7c0e081c92a8a1cb49508f75115a20cca3e83412c565bdc07a87a50dc6128c00743418392070430596570f220d04007913b0065551657082572aae21244058e8103920e2c17f83df064a55bc59b94bb00aa2c343148d17135a2914aa2556f87be0bfcb7593650e3a106420b80330a121842a9cc0ed21294e7631d860884af095c57950ed838e418a1f6c59b05ea0bcc8764341894654e4b28425784ae0d041f694ab29b94a2e7518b369b8f0bd400343ed8682095ca6e83ed04ae0d046eb884910160faca4a8dc712d61dac5918acd16622a7c54391238da65b5a6e3c3ed1092202c1f58379107e380a1f6c34104ae0fb4a6e4c6986420f1a44bcae12dca2c321f6c34104ae212440582ff07d60fb46998dc70682212440583eb05fe0e3c8318325038658acb5f80a918d10fb6424880b07d60d0417f83ed01ea2db441c962b20d609fc44b885906450fb6424880b07d60d0412b82ff07da371e6e380ed1e52072c146896a9b8f0bfcb1583c7004a0084946960887db212440583eb05fe418c0e196f72c5625ac298852b01e61824b5e800e86832124405834107da36ce17f86bb04ba172ca2b87d3006603cc1e3928b23890fb6424880b05fe0fb441994ad12c63a3c424880b05fe0fb441994ad1d42258c0a58daf23f1258e07a8db32dde184a1f6c34104ae212440582ff2b06172c9ce83ed01ea3a846e389632ade448c9878d60aadf471c9d0c50323f14e76424880b0682172c17f9583071e59541f68ea12276418c8e387950a06561289dc0f505fe258c89d83211cbe4e8a89dc0f500a63a9c5c5496380c2023402943ed9092202c1a085cb05fe560c1f6800e8b971f5412d945687db142c1a0884910163eb4019842912c6008cb28434184ae212440582ff07da20cc35c86bb17ee2c3445c800f15c203d42e58eed27422cdc6e386290682448c6d98d611d1e397c214512381ea0bfc8e2831d0a06014c7538612868315fca0d91c700aa140c68b8613135218ec1a04dc7a51a072c1458b6c8b972b84586838f10da172c2f64bf787d62fdc89d800e87db095c424880b05fe448c12e83ed0352) (ReplayFast.packedGroup 6 0x4f0e5708b3116564dde8d98b18a6df0abc1598716a6131ad4984533996623494543530784aa1e5c3b152cf8aa6153c4bd52c989961222784cacd1e122a1a944ce7318aa2e9c38b51e385721f8a89dd13b2b612d562658b54a33f0c2ca49516da09642aa89ec71b0e2a0adc3f150f590761cac0f6871aa10f42ac8438050a157564402850879716412a77fcb3116321db45954e738e36492c38a4df18aa6153c38a4dd18e2e155c38d4da391561ccc2254ca7964631ae5988da31631014612b8051107a193cb554c61a1e643d42144b6d87d622625b1c6a10e95290e32993a291a713fc299480b860a31fa2e5c57f13690efe1868c6a83cb45f411e405184ae01440f288d3210e290a0f2c25700a222ac0f282ff1d020f7c1c583250b9610544058b63002e5afc1e3928d0e660efa5b1ccff25121ccc00c480b91560e2c2e5841508320f7c74091e303820724b5f962b0c225434b2b45cb87be2d5c232817b2d7d0efe4558395215645520f2c05104ae4ddc1df880b05fe07943ea82b305720f041e58efe83cb014412b937710160efc0f288ab16c6329c15882ab16da172c17f8b371ce60f2c5918ae110022c64b0583912a89172e2e58db32c8a1ae48e2967e96db38f440d91c5260e2db40108c60994f00c426b82571ba20f2c6f88ca71dff2cdc739cae116323bfc5954df184ae22ac91c960a9ba30bfc6b083c101da03d49468f289ac720d441992c8994f096cb228d631be253bc07a8ca69ac71e5472d84b101da5124653cec51432003a405c25700a24b7c40585731ba200ca405c8ab10153186146960896c70bfc12b883f1dd63bb41bc92a72b1206745b1480b9ac617a434541e580a2095c45587330896005c0f286510ca600cc16d838f10e208ec33c82b71041079612b805111561ccc225801710160b6c1c7823b047a07940e18b8b2c39202e12b805111561ccc225880b006615cc6b1480b9ba2095a1dfc25700a222ac39683bf101619443298e730066329c87982ab0562318440d87a7260d329e89e80ed2d7e1eccafd80270aea329c630513d85fe35841e491c5054e318287ac2ab104139ce12b80510e5a22ac91c49d18f221ab471a480b80a2095c45589d10ae6202c6b1c691281e18324e8c25700a2467c405803311562e2c4e8961f21e927468e283e90aea45b2405c72d115617a443488330c1a03b44e843bf80a21cb412b88ab14a5014612b83bf00a2234c3288653227a202c521d339156d202e12b88d3071622bc02886530ca218ec8f18017284e5b1ca8286ad1016290c6b182ab296e11ac0bc90949ac71ab4232846302f20ab415390950ec5290e21587e51486118a405c6ad177e0fc4281879b264d0efe12b83bf101622bc31d8e731ac60efc31d92cf2a09478e67f839702f617a48f187310031251e1cb817b128d4b3e12b880b115e5bac9bf82ff1d020e2c710947d03924ef41928027023611aa957c17902414a264578397251148f617f8c68a3d71ab412a90950ecd202e1df863b2a0a202c12b83bf0c762dd46b1cae1166e2c8c579880116622c6467191eb1b452dd64508b7490170efc31d95051ac620fc41a8257077e194cb75880b0c0e59442148fe7a38a31a26b1c3bf0c76358ca824b69802e08f221fceb716d21b8a1dfc257077e467c91e843f1fce20d44198b8b0c12573c9d192cf00662d9c717828b2c7510fe5c58257247a10fc0068833038256845db443f84ae48f40078833087e58dcad08eb6a47b095c1df92af247a3f9a967d219001d4abe6cb8b8b001e1abca784eb78dce0a343714e1f9c3e03cc5c580f1001d387e016802f2c2d385e1cc8e7e9ba303cca8543bf9142226444a8e7307de2dcc2978b9f0d221a2ca5f85e902f9095e6e88101077e1eac12b94dc96c7288c41c8d332781095e12b810116c60efe6e88257077e014432d8101107a385cad888a3255e22641fb96ad2d95385e6e881012aae533a6e8c10104ae0efc028865b0cb220f46e88e17115a414c791838b1d1a2f646da85bd0066387c41b8303001e142c50c95d10a6237c270fce8714461f5416e800f00ca396c75b8e1f056211a2958cb3124eb1dfc58c4e1782020efc8c08dd1166e3a2458c8b2327862cc26e8c3bf26de095c41e86ad107204041df838b1d1a0c0c70b86db283e425436e83f31ba20caa70bc25702020efc028883d0d5a20e41818e8d0716196443785bd001e142c50c924309461b845df95de9a4f0b7420d8e169847008c01087ba98270adc3b443bfa4ea0efca6e8257020249d41df94cf16c720f495048498bc217321dfcc230202095c1df96bd1826212441e88fb9f6a003a424c65b0cb2349cb2943bf877e040412b883d11f6196432d8fb516c50efe12b883d1b2e0efc63f830d109149d608087ab2aae4604b035053872a22b4399886a96c700cc20b825b2ca6003c35c850b16c61da43b587bd16462cc458c86992ba523ee12b88fb1847040420a8c2322760c141bf82571f0e5b143f0883d2b123f540d1800f03f63a1c15482af0792387423488ad2b61308e12b8101107a0dfc616809f082a1f8482992cb250600cc00785050c112fee41e8097070a54e47c346d185b607ac11d41018da2308c12b94ab17f64ac493a872d2c2a2c8c55b8b37159a331408052b197f6308ca5582570da21ccc958838f002e4b1c93acab7295e))) (q (q (ReplayFast.packedGroup 6 0x29ac33a91770ff205740ab87c104de239aa14d429109553160378a6aa85328bc4f28cf31aa7122cb194b8d966a53145c68b3721a2193c6a950d19176331a65fcb23197e2caa5c6cb31166e53145c690d0926707840418932a1a32cd43559429198e22ec333864f0ca2194ca76863b15c22a7ca578b2b159a2adc4008af300660d8459d82f11a6a4da41498a2f145a28e45f98b5d11a2433c19c8083010a43425c6cb8d298943464268a3911a228b46468b5d146a285c5178bf30d521a9cb8e8007122a23a40b287c1232249948685429a85222ec33d93fb2b3a129ca1686db01da5b12a62cb35298a5304babcae109362c62a62d757166e49ec9fd848b29895d5e59b88bb24f520c65458ac114aa0bc4418575586be299aba9c11f2d0528f63cb8a3d10355d460e486e4a1a3434446c973105ea22f2868d0d120e2148c292953eae9f1c94834574d9f0a0ec2544c361245e2cec5168c8d16ba28d44fa8a2f182a0d8486f8a88ae971dec3be88dcae9329c41b78a54ae1f0b044725191a43637dc3f850df8f0a437a544cc15247615fc46e8a89232220b4261970e8e8f0b2c0e987470875325e4bf8c97066d50be1e88e6aa42b1aaca0e4d7f90665b7a544c57f26d21a8c3529731005235fa2dfcf690b3626a44d68b5d148a50bc91188870b7e485454457478e563462ba2c48309a1583656f8adb2c1a4372418cabb158a2e0c34d8830ae87252c2dc560fac1e24f24f7c9ef1a851e9e3d3881cae831aac3908714ae7f0bfc192573d871a08d2b9dc5090d662eb4b438e8b1eb21c5a9d5cff7275646eab9cc2f11c562d7c680971d117a07742068083067d49763e3925cae6f067c0fc5735832e0802b99c69b21b15cc646e88d9000e5c740419042ae5f1adc511572d838e1baab95d4151b7d5ca613f8260ae4f071c1c68322ae371314b8d572585921dcc3f957238fe61fc48689184a4bb077492e56e585fa5b924f4ced313d21ddab90c1ef28195b9604996e4ae3f125417c915eae3b239445e808322d15c6e3218fc6ae33126c68e8c990356015488557178d6e07a46e8571589363262b89c49711cd5c4697f8336a61b1aac9864e679cce2ee2b87d0e306621be286dc64521b52cf61b08b3cae1b461446d83cd08695c2e1e688daab931accae4933ea7131aac9c457098d661cac8d055db8afe28bc516897f191a1a947e395db1e6d5c1e9118aa29ed32a8c7b48adeac1b583456d5705890212b256bcacf15b63a0c56b570396062b4cae68ae4ae03315480c871e8097012c00751b1838246c2b7fcc1f12d55bf60b0835f22b14d5e228908326ad5bee290851b0ce15bd6594869b162d569e90c86090c1a140c0738e5b2b4d5bce0e48f32addf20bc1d556eb9fd212ac3b2852d054e2072b72c37706a5406e2f2901a9c1f12f403f874f2082383c415882f0b161f1437c8b832dbb102c5ca56db85c2070c11e56cb8032032ab62cc1f004e226c14586e4974b0ee45d2889aad3f01bc195517990962e6c71f4e9d871a4d4a6a7cd4f22f25a7c74e56bd8d5637c46e986e3244e10faa39d473165d45de3b69176ad771ad45aa80329b3f05bc6cf56b183da5032b55cb151aae2c02b49c1ed0e315a362418e78acff1ad441c5653860e524ab22c1ef279558ee1838b9cac6f279c61b561fab0227c2af5c033249657aa031c0630b5127e64fc92d0ac3b3fa43b296099fd21b543b450b18bce42c2aefc38f2cdd27be4f790feaba74a444179088ab7f2e0c4b88f8aab431b54064500b93ca15ac8055291897a075c1b1807f252233eaac5c303175546863ee91a0944f1f6c51354ff89a239caa0fc1ef070638169608e04a80b228443453c19be2120c73950e980a243a406451f5a782288a8b6c7dd0ed144ee5658a85161649ac53450ab9426370a65cc6690301318634d91f48d03382c6e140f580a2421c85586b50d6e1acc07a80f3029656821dfc8ad17c103d61df80f500a242ac35b86b5210e1a0432c904b0066107ca0246819d1e53fa1dfc0f500a244ec39390ab0d6a421c327865125be13443ec81f70e3103d6028913b0e4e20ec5ec83bf2276014439390ab0d661adc41b90871076412c07a961700621f647478c690d021c6462a95d28d0317242de9608877f014489d8727210e22ac1df868125bd0efe028883b210e44ec393944911561944630916d00660efc1538cb8a2db45b4028513babbe507c02890ab0d561acc89d541f80a242ac84395bf0e02412ca0f961d0cb2562c98c561d80a242acaef904b210e3a3c750541f80a242ac82580f50d661adc41b961718d20f2c02890ab0d561acc1f5941eac2f10a4a5b55dfa10e194402890ab106e412c07a803318d2014485586ab0d660f2caef941fa9765324a0f55df91422dcc5cf91f8ab7f014485586b70d6a20dc843883b2bbe56fc2aa800f0066198c07a85c90b7a31a4b04c053063a21baadfc05121561acc35b86b5210e56fc01894feabbf014485586b30d6e1ad4843864f0ca21344adfd5bf18aa478c38c55bfab7e00cc38c800f2ba70abc1df55bf960e0acc1df800eab4300b4007830d296d1a063ec82dd197238f4340968caadf09f4130555d8aaa156438a50e98a6243a2a0fcb37283e2222a9cc66327f239caa77c00f29bb142c7d654b7adba0f22a3ec2ad05521c5aa24c6790cfe21a2a0fca4513ce) (ReplayFast.packedGroup 6 0x22ec1b58ae90c522db459b49e980de2c344008af3159a2cc45708055150e2cac07a8aff1d9a185443c93c516321a6c3b6859d117e27a44d489af17e612546468969170a275c81786c723123dc48af53c580de03d45668055150e4cc65708b0d15fe18547668b312662350424593c513b14cc65988b0d15c22bfc766861526625412b67c06f10022b8402a86bf0d361db4919d757117d3d46a768ab7161a20045798acd16622b845438b2b166a22ec1b5884b19322ba47a8862b198e2c64909971f2e6541fe0d596d10d2e1b225b0c03b021a2d826decdbd1a2923ae47589e180e2169a475d75f2eba2b345158a6b00e2008c2f185d9161a058483f8a9f2d420de4543832511d60da40099083238a2bfc7668b37156e186433989d913c2240c46880b724663e2a83fd7632eb228ac5358593195e01fcbae8acd06be178c58681612ebe008401188eb071e2a1c00980b711fe2d745528ab718fe365cb7b48ebaebe41fc3a186db0bc62c342c98caf2eba2b34bac8a2b14d601c4193886b0dc222e447596cea0ff1d0c038802320fe420cbb057638bc62c342c98caf2ebe5d745668a2b14d601c40118aff0b0e467c59b908311325d864328324aebf01c494e575d80e20e2c761929da53a4662bacc833106a5ba4bac975b87163b0abacc83f2e3b28acb8656cf96460084b67975914560de4b8e8a6aaeb301c4a0d86d90b555c7654f80a916465b3c00b86972d8e574c54348eb8e5a20ec355971d0dc61b9425288eaae3b20ec9508acd0e5a1e8c59b971d0dc21d0ab8ec071004632dca9484a5156e46648e0837913f22a7ab67c4bd0dc641a4372848b094e129454381c1004e46640078071145629ac0b083690026138c4c68997191a24248a380b715fe01d4b67570d959a29ac54f8a87107620f45918bd715e620acae950a78cce2bcc76690a6a6630b2c33386ab0e4632dc37181ab0ed6342450a8a1b127627749568d4114d6585476650d1820220ec3558723196e07045d5958b1b524664998848316aa18247d695389fbb2b84333861515fe331c44d88bb02021aac39186e5062a2eaa424c203085a199c8688a87003215ac7ee8d410cee18ec0b08a6b07224a8c50b899321fe13843de84b31df60144766883d109143463f490d0adff160457f4fdd8ad62b84333842d13b2276c4d68991142e166c27090ff0b0212cc3de8aff1df60402729c9af17e6264c4eb84e71fba19da48bc019150e2b8458c9757166215acb7f8aff0b02245c30a89ab0b360d745798bf3153e275c7298d58adff10b433381011cda15eca8384ad2c314a8e4ed89af15c216842cd867700aa20040a792a2922f2a1c58c8b310b02245c30a856b0b3636244d589af17e62cd4579899313ae20f46c58f311a8212cc535863b1091245e59882cb161a5b3459a92512bba28d451c88db1326234448b896b11362adc1e5940b087a101c202816516a2158479856cd91422252b47c39921dd4f661c790ef00a14d6641782f505e616e486d908499ef20ec67b526395c22bcc657883d1e321b6c4374e7d953e2b34535835f02c201fc33385af29562cc473e9359156e2a944aa8d3512ae25744ac80550c8619144f28907129627744ba80b70b725b349ca843716a22a1c1e5810d071e5c34195926309b606ac0e386cd16314d66a558b3114d605841f580f524f6226c9ac8ca5071e219454385a7272a01544ba89030165329617f8325238e01c4652535981ea0fac44d94ab14d616bc29585310f3e18242d5863b204e477273ed4ab080252bc17f91d1185e0fac07a80ed2dfe49ec5d2889b0c122d641418e8f0f6a39f4298832310ca16928cfc6670b5e2bfc76686191add463656686670b5e03d4570880115fe3b348bbc6151add409e02a8f1b0166409c8974f1b95fe03d40349591233e4d622abc6ad0f322a3c78d85570e0a1f948f495d09e371ab43b08483126247a2678cfad006530aeb4793d8971b1aac731465f966e2cc40ab8425171a0fe458c884b145e2794a75848b165618342d580490b4a2c342b591770da62c8cb1988410bb6412c826865f27f217525c6c8bb16622a7c5958b8d109628dc4838a35142e199c2fa8acd163253041b0876d0916486c2d285ab0bca175c02a849914d62bcc8ac815502b623bc8c287c30fe52e3656694c106c2212c2458a2d146e16942d58c8d120e17942eb805514d62bcc03f8cf11d81055e0ab8b34937b196442085bd2279055e598918d171a055c4de8b3682af2cdc615918d171a2a7c31d81569a97200486d8af282af0fd44258a3713ba28b45ae8a35142e2cac5868ae11aae15ac78d862b0cea226c3b58c1f0f5e1eb43f887f90da61f043e18b2302ae29acb8e806b06ca51145434157857a02a40ab801711ca23641638a870e4a352ab8ec42d14d63eac86082ef2b3b04a4093833898572cdc5c6842d0c762c346158b230da62cac3508a9f1852212c51a8a37142e27d44ee89831aae15ac87e87710cea09cc0858e3898572e348c686ab07ea30ac44d84a51e5a50b460f86e1285603b4ad7518d966a2cdc8c68b8d285322a463343f991520fe28c6d18d2787212c51789e5278546368c68b30848f091c3a6518d8c762a7c5958b19161a50a432d865900660a4c8c68367282629aa8c6c76d0d3621348c68d13146a28dc2458a1713ba16942ed856b0932)) (q (ReplayFast.packedGroup 6 0x1ff6572857f15a51f6618881690e4e20ec5ec87d9072233dc5868b3710622b823ecc31102d21c9c41d8bd90bda4414bca87fd09663c943ec47fd9ed21ff4418c62910475d5c5668ab7290e317c49e4311a05620ec39388ab14a63464188800d0d6a32f424188230fa21c5c0fc936f0ed1208e41d8727154222ac52983110d6a21a42f18169153e56449c147fd94d22a1454e8adf15e24634009874f1f96138a3ecce112706199654591d715390c46393883b115634645508bd90fb2199418886b725550c4641d872702d222ac5298d1917b22a8443487d90cca1ff4435831f06220c6c94681ab1e4a0d6c2f19239039632f40128287051a1a5cb528823205651243048ae315763af4570883115562ad424d8dcd0c3e2a9a55dc3c70782050c87947fd8e2a1c6435b81f924a60aa4146881a8fb313449dd803119751996393883b115621a42f18d1914a62a8491c816917b23c944e08cbd0d2e20dc8158abb01ea364c3eb87d90cca52dcb0b8147001e014c02a928b10911996b5f940f210e1ff40a286649b271c640fc82a9056a0abc71e95ee957740ac41d87271156294c68c89c1197a20dc34b8f2510d60d6c43485e3154248e40b48bd91d7a0f2c19480551b2654ec418d4af29da20c41e88b3690632aec2bf88309b272aac5518ab5155e52043ba8d929d7b05a441d8727154222ac43485e31e4a294c708d3831d792b8e7088ae3159d4e0ea76975710022cac55b8b1925160bc4a274ebd951a2a4c54b8a9d1d7a126c9c14ebd9d7a2a729efcecb2a960cf2924d1030b3e463624d8b16a10f0ca4a9483e70aea3c4a6c9c49b117d270618094928b7f187cac941698e4e20ec3558169001a070479789c12e821fec43485bf0bc62eda2dfc83b13825d04393816923860de4355800d03823cbc3fd8d930f462ee43b5839106b61b9c5ec88eb0b7d364e78a8bb69383364c45589c09b271aac393816903820c04b74883b199600345ec8bb71e2a4eec2688cbb8fae4f7a4e0c16903823cbc3d1876b0e4e470c1c8837906b61aac5dc883b17b21fec4e08e9900e2376a4e0c8eb0d561b9c2dfc48b166e2b345868a9f15c22bcc4008a6b231a52bc31485be82d31aac393883b2f325e7c45597a1197631b41bc82fd283e270477d930d099a11f426581f70bda0064371803302d21eca4e0d79f11565e643fd89c099775e6465d84cd2f3232ec23e8d8510765e7c35587270dc61fec98681f9039a1dac44f9657297612ccbd088ab0d7e2f6437696d720060e447478d93210e492265dc6ab0e4e20ecba0979719755b5ebcf88ab10761c9cbcc97a10bda219444f800b0d562f646c286e3197600643b587b30f4a1fec03596ed261a07e40168e8f014e032c0a796d72eda3b34586867313ae305459b97a395c2518455b4e1195c63842bd0c6ab0e4e5be481988eb004d296652c8ae51a8a2aeabcfc6ab2f3220ec3938d1914a632ec435847d196e0c445d5579d9596187c55c4d93966e2bfc54f8ae115e62004535861f1b261d3a924d3b5153e2bcc4008a6b295e49227a7cf4f1d9532ee3558cbb2e815e6e01882e6af331aaca4bd58b001d22361e8888c954322ac550548b8606038ca454d73a57a02e24e0c7d10d561c9c37194970fb21f5c83496f9107611f425180330e36006401381f918da0de417e86692f3235cc4e0809f02963092bccc0932f3105a604981692f3301ac0654d739ae617b2bcbcde10ff641a2bcac83b10d222ac58657938e662fc225dd03718de00bc99a418183ae12ec3e286fa8273047409c8180af2305242e657858ba617340a49784a16342c42ec978f907a2fc2bc3d787206d42c6a0990b0af17025c81b85a4af13122c78c50b19e321cac81b9787107a176485888a30e62218c3959037013a027cbc485cd05fa22846ed80712f16420cbc6d5c1004d5e2e29884a1019225ac0078661250600c46f95789a03211f4637800f0a6200c4941896b084d40de2ec883d206d42c62ec883d1e2a21b4858872b07061694bc39037a06e3102bc3c5d92f0a00bc0a48c6f273d5e1699a85a6af0701fc89757819432347cb2f40638bce018a83ccaff265641e2927c781249d5dfe67b8b369c1f27cc4dc89591c1d5df68a38afe889f35642278f86aef726346469146aef3178ca0257778392009abbacd35153d5dce0cb8efca0ef164c2f39077195d5dc625b84bb16a55dbe56a8af70c2a2c02bb6caf515fa2c2c30a8ade8d531aa44bf576b90761cac435576980aa288abb3c6b30e56507abb2c49b13ca2fcc79d860f8c1e167a4a9cab712a62b32287cdf10a1d304e7ac8c12aec72b84400859eaec328bca35536d95ba4db4571859caebf20dc2444f7b9ef638c2baec6991a295d6618c8838ae3f5a2401356f795c22cd48708af2a78b2b8c9e2859c95c716042bf8ae2acc32efcb308026ad9f07b416c823aacff085c38d53c595ea185457e5331806200b416c823b18aa1182919cbbf2822009a7f7c1b903ce08e27eec14708553d46b3f800e93d30afc2028fee90932c64400923315c104065668b3100de2b840358055150e2cac58689e91ea25b3c58c9331020218a459b8c1f1fb904061c88b0d159a2cc40378a87020220ec391886b1172434424588489ea32c345798acd15c22a1c59a8f5106d6189c57449e9961a2bcc566806f15c2015454389e9166a) (ReplayFast.packedGroup 6 0x20cc1c393529d7b20d403891a49d4333fc0bd96109a6b2a7c5798a6b159a34d455b4e11906a590a6bac83f18d933de1b2836f153e29ac17e90c098fb35d44254bd980aa01bc567c59d15c1281641f83831cfd270657f85a72bf216923c6c3872cdd1d16a8394fc807330545f988750b02441c443859b04f2043429188c5003e23d45028bf30b02166c291887512fa126c3c6805b007600e44bf87452749000e43a800300724e94817853f8a7e13d24d3c5d9107a3c642d3903709764cd432d85cc911b5dec74a46f3859615ac00981610cee27644ed893b1322285c69584e50de643f2434c6db2569208e0a480d08623178c2d3429586222c3443f86cb07220e3c1bc83110e4e20ec5ec88230c760a542d78ecd0da20bfcac8949326111b4654f8ab705e2270214ac6d1104618ec43f86cb071e0de41ad829502d21c9c41d8bd90fb22b3458c8a8715e605844d385d90b9a31042598075002602dc4808905182a264c49e8dc509c62adc595848b0d6641942d44823852a05a4393883b17b21b445668b1902c219cc4eb8c15127a371455b8aa716551b46365839114d51b2e393883b17b205a4188829519ee1b444348b0d104658545708acf29764a2c5958acd16322cdc5359757156e223434d8a451496279c4d688d10d96368496881ab00aa548c54f4c5f879e5c2a567c7271076317a411c86919ee0c4459b872710762f640b482950da2208a434c8690da233dc8018295062205a417f80f51d9a16bc553932b25162cdc4438a4513ce26b45678caf2eae3f5a567cad115ee2be46d0849b0d36015436581ab064d21a60b48cf70da21c9c41d829506222f6463e8e1115a62ae456f8acf2c2a295c0b0867313ae305449e8869154e2a8a708c311161a1c9c41d8bd902d20a5467b86d118fa2cdc5668af32c2a29acbab81610ce627644eb89ad182a166c49e8581156e377e07a8afe998b3c943e8931f0ec131f667b8b370b5e05a467b86d10e4e20ec14a831117b22b84bab88011046348c07a89a9135a4cac57f8969148a17f444384e90ed656ac94546d186222c346629269002e1c9c36896db2006176441d8cf706222f647088ecd166e17d4579863b159a2a7c5358ddf18f9384666290030bb249a4393883b19ee0a545ec8af3166e2b3454f8a6b02c235bc339882713b2275c4818959182a5bf4552888b00aa2adc1e5973e998b1b44934801720061764393883b10d633dc14a831102d22f6417e941f03de4e9c35986b50476452c402871929a218347668b37161a2b345358aff251605847bd4a8b88023582512c587233d1b4680185d924d21c9c41d8cf7062205a45ec86d10d6a2eac17782ff05fa2706a578b0d159a2a7c59b8af314d62adc66295be8da32894187c9c1001d0a560b4830f06f20bf414a86d1144a412c5d546d1861e0de414a9269002e1c9c41d8cf705fa0c445ec93d7283e4e9c36881472096109c75085c19d722cda14ac30f06f233dc17e8727107631b4188816917b25db414a85c1283e4e9c545804d20951706bb680f505fa0de441d8c6d2a0202f41aa8c250b8207dc0a184268b8320ecbb680f505fa0de41aa8c2503ee37cc306429586220c3c1bc8cf72eda03d417e8727107631b40b48bd9052a2a2c7088aad0b82196c7a583549c231c9c188830f10760de417e8cf72eda03d45ec96b49b27288c02391f4955b0bf41bc8e8f1be6496c61281f5227e002c7424a8ba74e183430885c10aa23992187c31102d21c9c41d8bd9061e0e3c5f88cf7155a532c2ec976d01ea4d0c6c98a8b2a5e317e79284cd18bd2a2e52588d115162c326c9c30f071e5dfa556c30f071e33dc59b8311161a0c3c41d872717e22ab42f396c0953b52f454e4aad953e0c44187838f19ee2c345568d931c2203d4bb64e11abbe2cdc30c8ddf9e362bfc9b185aa9b270c441878b0d10761c9c1c78cf717b22b3459b8af314d631f64fc8ab6955b1c9c41d8bd9159a3a9c393883b17b20c44187838f19ee2c3459b8af314d618a41af8ae1002e4ba463e94af155a2ada63ec65d05fe2eac35a8c7d001d0c3e550830f0e4e20ec2d385a5138201a400786b51d7932f60348dde861f1c9c41d8bd906222a841878cbd161a179c2c98acd153e2a1c6578a6b20ee33140b08013016e23fc5ae8aa5156e409c90e4cbd95421764393883b02d2364c00686b5197a11f4bac85aa9b27364c35b81cb004a12ac6694d939dfa494c0cb8285051a37ec65e430f954217640b4872710760c3c4328d9306420c541458a232e5e494c0068efc9b272a840b4830f10ca2894825872710762a84187886502d228946c983171071364e193941b060216ac7b98cbc861f0c440b4872710762f64435831d061e38446c991830daa003475ec47d1979364e6c98025050e39ba708c5ab1541364e789852d1cde47b4a3e82e69a6f2b8465dc61515fd2a86a5587d98e4e0c440b4883b17b21f64bb6932b166e2b345708aff0b022a8449e8887156e4a2c553c6b32b212a865708a45135a20c6bab859a8fb320c4393883b17b21f64b0a80f515422cdc5538ab698bf20ec3598e8d292d2a9e5668a9f2c1e29aa550d6c310612a2e314955114ad1f661888b0d15e61f6407a83111d9a46a4bb68ae30e4e20ec0b48b3715c25d5c8969593135234dc792486995aa371456c47d990021f62418c3111619)))) (q (q (q (ReplayFast.packedGroup 6 0x5b41f491951cbe1a42a27c7d10d661d8440c8527238d25c676389711e9d2a2e39487d1166a206c41087911cb615742b98b19292e00cc54587910f262cdc3cb8e5b0ed61f4435996090ed24c6c57f932b109628bc60a88870c3e513aa24c7d10d6645ac9c1876895171ca43e888210ae6206c3b58e5b0aba1e4458c8793292e00cc3cb8e3d23a62a7c359875929022a2c8b5871710824eea545c16d166e07340f48f592892003c0728acd16760d845178a2d13ca30545ae8a8b19ca2b8403394bf02424cac70c54818fa21ca440d87591cb620842b9876b0aba1e4458c8793166e525c019816d0f2e38f48e98a9f0d660034a24825f159a039459d8361145e28d451689e5182a264c5ae8c8d290207345458ce50d8a1b1c570848b03561224a5f84b3099a2bfc9958af30b0e1d3c4bf8a6b05de4a6a545c825105a222419b83cb151552068b584b308fa5202a4bc6b303da468c8b5884109663f7c4258a3513265206985944f8e862b82a24c02d04be4f9e9bf841908cd4e0e98d931ea3a7210c0f7872920713c9e39985e723a6005c793823a989b20f42d788ad270632bc6265383953e0bc4591883d161a164c12b8aff1dbe160430a92a12d662c629c0c72710760e5c435535795c24d2630f8afea67f2b7430f8afaa60b17bc34751fda02a17528fcc5090cb218228c5c51d1b8540e6359903883f300c47c8955d0e5207e28bbc481001a00942989326944f3fa43048fad0cc644942988a26a2470bfcad750e586ee3e1a71bc2f10fe21fcc2b08e37288e43945a8500fa01e417286ec31d11393ca60cb81f89cd33d643b44d6f8c123eb433d953898630e4c6184bf78ad6186486e4b9d919a264c6958e6909c52e2e1c588af10e1227e3f6843c834f1774a02410187162fe2026c3eb05fe2db40d38009001601340808069064a45c4432802510b312ac2d441018202069c0268b8b00125afc44f80652691108e2f68bf0809b069c00483eb009a3e6c44f404d90b201345b6810108461bb41f582ff21da069c4518049064a0de4b05404d87d60bfc0d3800916da20f441c8c7f113e0134024832510ca510244fc2ff07d60f1c5ce962a88470bfc44f883d1072108c3558b228847227c41e82ff034e20e4004810107d6108c5c596bf078e2e74b1586b316452e76141896a9717069c00482ff07d645c436bc02526ad108e36b81a7107a1d5c5b688a311420bfc1f58069177a176485884232a024a3421483c7006201348fe489f913e2bca4b7c379064921660d38b6d05fe0fac42c489f96da22843ab8ecd034e040417f83eb26122c3457f8a6b0b0e058442c8ae10c2a35bc3398a9f13b20de44d696b690b301a419288650b4d1d5e0d3800b001203d45c591f92c722fdc79646d7834e002417f83eb185e0124afd9170834f2db444f88a31142040417f83eb12d625bc36b9309034e0c9403996bf1c020f1c6348d610eae562407a84291cbe051c42c88571071216642c8af31d9a2b8c5868a9f15c22bfc8bb8a6a90b320f42e841a796da1b5c4b780f512d6227c45182ff07d60e3c1bc8859173a3ca40118021034e20e25cec2ff07d60a3494681cb23a20f1c55d9305001a06740a180231c0210a43b480310a191b5e36b896b0f5e1e641f582ff12de2db408096bf2c56509c42c8b9c8daf0fac17f896b16da0c9488588590dae20e24b7c96b16da0fac4b78c1f0f5a01c4652910b10ca16b637085ac92df448c4b5918b12de2db44b5889f267e1ed49b1c5310b494cfe4f08b58a35b01c45ac496f96da227c451896f02020bfc1f5886510c20c8c652801703324a343cf8261055e08ea8c5cb6d224625ac3b5889f11420bfc1f591d1078e050c8d68325194a462c3cf852b0a62182478c85a51d1e198c4308857160e1554701800f1cf22c345988b2b1646284457951ad85fe0f1c43285a50b4e14c438e512392d61dac5b6889f05fe0fac01287a12bbe3294984837910b220e434b904b153e2cc45439123164504061f58899113e228417f83eb07220c8c8d680f5064a01ac03093050332040441e85e1001e20e4357933f25194c1617f83eb26094cfe41e949521de003c743960682032284586839107d646b407a8aff15c2227c59882ff15e64cfc45188a1113e0bfc1f58391064a01ac080934996b225aa99fd0ed16324cbe2b589aaa613228c5665305a7024742955cc1f0dba2e42934c77f1c613cf69568f3d1e61494e0b08676a43b585465c92a9044a00628fac03f1885475e00981ac94431efc69246f790f22882199ca2d16ba075c1b28a3513ea1bdc4168337191a0cca79fcbf31e7e25fa6c8cd911af946a63de8764a34b187c6c44b9997aa161c67184bd1afa19245cc516b8e5245aa6e4cdc90df54226ae9882b2111467e003974a98071ccc601512d8042095499f51058f3a4c12879c5890d4e25fa832d06510d91f663ec9087871e1b2a832c86f0e6622e2793d73504792e660418b990df61be43e38f26a05f14b43485027988e01c484b500385fa4d4a7fdc8410b92052473947738ee63fea7e5c0590b392a8636583791541312624d856b189246ca6a6c83d1a99334617e830119a24fe4bc84cb987220bf46ac8f87027a32e27bdc72b05fa4f449f3941e9ee74d247634f6990761aac77d8f4ba65e1c6a0d3c837238a54a438e83c718d21d5c0d34f1b906a) (ReplayFast.packedGroup 6 0xc0c1808837001e319c24488a927f258ca1fcc7250e561ca418182fd05fe0c0441a8387177e3ea43d88e010f6a21fc007923305be01bc00b96890e1a5d7c7d9851107f2055cb1996910c193ece017952b08c2118c454817e9f532efc395872906060c041c3816d00e201bc5ac8027002e0b7cb4481cd03da1c34007975f0a0e00cc7d985a51f52175c4594fb388d604f4b394fa985fa0bbcb19817308c2100459a884b145a2d745798a6b153e01fc19f4ca3910e2cda408c16d06320c040388b5900de01a41c3800f1db620446514f8d8ea21c5276dc5311947009c5d2c0171945204641a86b323420094295919509121c4c00b823882db1acc0b68971106a46844089355104125c69aa952c90430e1c9a595492a5a1eec3e89194902305b41c386b30f322d6476d879f195a0caca71966d194a0c0c00791750b5611f4b04871b0fb6085c925816b05c304840fcc14308c105b61c381f902da0b845ac8edb0f3e53d41958121194a08ac2308143085507e63928729070e4d2c3ee81ed03f21acc76d879f29c61c7c80c85aa82db05b41c380330fb60b845ac8edb2c8232b408a966d1ac20c0c00785071d550b863928729070e4d2c0fcd3550f7505b61c3816b26aa48ca046c6b30fa2474c0b68b0d011a07e43b587910f261e5472d8b3705c22adc744946b145e30549118889110e2b341e596c305ca301c1c384631d861d0c0b5952b106a5c02170c1f9011a05b459a82e110961ca43e882e510421e4c59b8e5b0ed62c345178c151c622bfc07692f3166e38c432ec61115fd0c3683d8afe85c307e472d8793166e1dac0b68b0d23a62a7c59a8acd06c251ac5178c151c622bfc07686110d661f443c98b370ed61d64a2b8b0d166a2bfc66f8e3083f31f44394808d103205b4408408d8e521f4435981f90f261d8c3b0808d20721c540f48483001e0b84012945f1eb10b8639481f90f261acc3e887630ec2023481c871503d2468c6f88033061a05b401382e11f1a2072186c483001e008c01080e3263e3d649d0860d061a397a046c1f90f2602340118450811b07e43c987d10e5205b4359876125e6207417082bd2766210457991d3153e2cd44538acd06c21d8c01394590a0213f457f8ecd0cba226c26880330b0e212c1e5916b145a28e40f48f59191a23440078ba5076610f40a7814d011a5b2244ec0232106530a0fcc16d0e522cdc45b82e5101a22743b587911cb607e441a884116322cd44258a2f13ca2fcc6628971091659724b8c6cd03563ea20fccb3702da22dc44e8e5b0ed61ca458691d30fa21acc59a91a320721c540f4884b145e30547188aff12e207e4ab2973a92e32c344258a2f182a38c457f803312e246bc9fc497189a2120c4b84cc5aeae521a44ec16d05ca1f44394881d10231acc407d2f30ec120363e886b30f2a207433fc5270ec105b639487d1166a2044407816d0f2a15d440e416d966a204440691d3153e22c456688a5166e0d843949039039a203c35991a303d219fc3b58a43156e1e5c72d87d10e2a05b401984292b9e132c00780e9061a22747d9416da70605b2521cf4f1f9e488a0b6c97102da07a4359876904be03947d9497181ce184233fc7d1103a19fc2b980332b4e1acc662480da3a62a7c59a881111622b341b088a5166e1ca43e886b3108225c433f8685101a15cc3b18761109e28bc5f98a432b4e4864add860d2bca00cc127802694872bfc8bf8f070b4a2b84bab861f284525c659a8811114a203c8e98a9f11622b341b08b370e521f4440e876b1cb61e5c4278a2f182a488c55b897101ca05b45218fb3909e28bc60a8b3715fe4cac73588870796187c090807115c125c640888a5166e2cd440787d10e5220743b588b1159a474c54f83611082213c5178c1524462adc3598971006607b48b5825b1d8f5d148b64971959a474c01884291cb61e443b5884115e620d48e98a9f06c22cdc3e886b3109e28bc5168c15191a488cae78ab715fe4cac70385871cd6221c3ac83cb0c3e530c1e18ae12d92045c996863b0996156a44ecb37023a0454ae783c3265650bc55b480f9162229440782db05c21f44359889d004e25c472b803292e30b843e886b3113a009c394802f12e245ac38b88410ec21404268497185c21f44359889d28b22bfc01382bd23a62a7c5668361166e07340f4821f042e25c43b08ab70a02003c1868a9f159a0d8459b884f145e2fcc193805500d22a2e8818ae0913b0b848e98a9f159a0d8459b87d10d66008c44e8a8b0ec24f547634f738c3e2b82763d38322d52a2e17082bd159a474c54f8ab71d1252bc17883d11d8e25c44b981cd12ca3ecca24489d857a474c54f8acd06c22cdc44e8ab711963b1a44ec2db006639b401187d10d661d8498f94809023474c54f87290fa22cd454582bd05ca0b8416d8acd06c2513c0138811006610a42b988190ed61e4c59b8f73156e22743488555290345ac9eac21f042e471a44ec17727aa503c6b0481195160b843e88729289e009c8e98a9f166a0b945668361057a1acc44e916b0e2e20d49c1816d0ec21dac3c98811166e3dcc55b869129020f2c72f5481a97e4cac735544f8f2a15d440c489da3a62a2c17282db05c21ca43e886b3043e085ca2787930ec61d8440c889d1eb2149c5b9544f966a0af454f8acd06c207343e88b3712e22adca278e5b1022)) (q (ReplayFast.packedGroup 6 0x227435982210e2e0c8c24184cb001a1acc04e838705fe1da45058eab16261c3416c8ab2844305bc241800d03da4a5417f8eaa82df2274030816d013a050484a95850d660e1c0b787db1fc640ec38f81e9001e141cbaf832282df2274030805502da02740a090952b0a1acc1c38b771fc640ec38a871f0e5607b40f48221044a003c58480332cfa28640b7846b1166177c57184af213b2ccc56f918d193140ee41a83229fc70a340dc87bb001e14ac2444b77913a01840b6809d02824254ac286b3070e1d445bb883509124d741914b778d660e1c5bb83232ebe54d26ffc1e903512dde3599758845708acb3f4a1f88320f0244ec6b3070e0caca71889d02de287c9f08d9e943f22740b7817b070e02740a092330a560cac0d59095269659b40b6876b143e00c43ed84cf0aaa4654992917112e1287eb36838729c600cc5bb82d92e1222cc231489d870e02740a092330a560cac0d590952696538c0b695850d661dac44e82d90456085c114871b1ba2032c06984b30066287c2e2897120762e924b8cae3095e25c244ec387113a0c0c1924d9f8e2a087438f4b2d965a2c5499f8dc096ef1acc589916d006522761c384612cda22741924b13aad64c8a4b8cb33162e2b7c4258b9b1e75227600786b305fe3794baf932309664fe43b48ae30e0a2e9467f8803966e12be59a8aff15c25d5c8d24141804600841f9806b288a1eea04ec38707ea0274257880312e21e7c5ac87a102ea227403590c1065659b4a7a82ff0606003c090814108c24dcc0a1842b01fa142c8b6414185b208ac114907b0282032a401c3f5070e0b94401497192e20fd40b68b77288a2c4a656c84127f2319e38a962922792dde04e816d12e201ac60f8b13a7862cd2584c1ed0442367c0194aefacfa3152533d3f922de2da462a48a985fa4782453c22b08d512be41b86b50d6e5b6465642e18e2e37443f1409d813a319a0abca6b06ce2a7a04ec97102da0e1c45482e10be6055c420809d095e00240058303195a20e437f95bc895f0fd41c384af0e120c8c0dc93f928b91c26420830127f2174a257c84107ea0e1c0508147027611841158cd10645027642082fd27a202749f7415782ae4f449eb94f5008e44e20abc97102da22a47f184af05c222a4453897107ea21fc0b683870e120cacb5f860d1bfe055a384c725051a06e410e887f0e121824b56850b0eb21d44ae4800e8e133a3c0ab86b310723e4418194ef006512be4b882e1002e1c9445488a707ea05b41c388350e16538c38483232d120154b5f81b914ce1844306852b095e5ab474785511d4e009c50c8aee85c322a4453897107ea05b41c382e1106a210c42094e31e360c8c02a96bf051a06e453386110c1a14acb568e8f0aa23a9c013850b15df00cca45800e94cf2c4c5848a6715362bbc9b68afb16ee5e0a589cecd19510b8645383f5070e2c4c1708e03213a20dc17e830323324fe489e802f2aba369a84ec3f5070e380c4b8876b195a0c8c41c8b8d03561a5c35a951d27d62c6459a8a6b153e0d9c6894dd98be61742170c6b310722d6417080650d661e643cf816d0602003c9fc87150ea212c42444b6982963762170c6b323422d641fa838706560c94b3682ff0606003c9fc907b0e3605ac10b82e0962722a44b883f502da0e1c58986b316b246845b483252cda53d417f8303001e41ec0b5812101ce3f8a5b4c16d12e22c4c454838716d20bf418c8dff1fc541ee3598033278242725b4cb7b16272c4c45488a712e20fd40b6838716d241ec8b5c6ab26a541ee6c2883705fa41ec7ef913ca0f720dc6f8955d0c123f8e7668b35195329ac54f8af315c20d9c03f902896d33804a4787b4962714c42958b69162620dc9649198962700945b480310f3e5c5c13087ad0a5622a40b68971114e0e1c3b58b1296d305b43d6879f0a56009445488a70ed625c41c3801725d25b3c130803316260bbc17f8fad29da2b8cbb0897f16561a6c58c4b1387ea32b419196bf03560f1c41c95af0d2e3b3459a8d1516265dbcb55497190761cac76d416d870e05b41fc85310a5614bcb1c897107ea0c8c84781b9001e1ad4244801709964fe465496cf00662da4b198fcf90763b6e4518c0c96d322a40b992f708c925c65b483df079605b41fc852b12e201bc19080171f661dacad78eda9f670e1c41d872b1fc630327d4cf5527ad3b6e995946316692da60b683f90a6214ac1c38325064601a40dc800f0d6a12245b48ca98e1220e25b4c16d0d6a2eac5b44ba59d9a2cc45868b370b82428c5794b6982da0fe42988387211e14ac35a832500d20c8c0dc848927f2005cb6784cb006612cc41c88431f5a2cd45358aff153e2bcc03f858706ce438a408c91502cd0fe61c38ec3177e5e320b6c38706020c0c0b6800f10220fe45b484a50a621ee4919806f06323b6a5b4c3f902da20441c38d850f620b942d5806f06322da2288c0172db50fe60b68811106a0c0c180800f070e1eac89583f91b0a380428887b524660a340378ba48a2314ac2884ba5974a1ed21fcc387094a14c470087b524660a340378eda82db1ca4395872507f2122c7d48ca9235a05b27d4c7250a6212ac39487b1232628ec0b6870700de005cb4443f98e560c0c18083f9004a14ac2d5806f0632005c288870d2ebe003a386c7250e521ec41c3870d0e0a08cc16c91948a23) (ReplayFast.packedGroup 6 0x353441e839105fa356404b844f19721a0c2e850b3838e42ca8d7c4cd242946b600686b12da9469625186e8a347128c01351938d56071cba78c1f11262e428c6cecd2a0945fe3988d189af31aac6bc517180ca003a8b5cccd1e2544e61c885e9251d44562ac8662983b228c60e510f906620d4b7450f7915e3032853c2ff060653a4993509d8e62005c963507d88ca11ac15582e886831ab41a096d0a0af1caca654ffb8a6615ec018854d1fc745d43b24c5789a24eec62b4fd5ae862492702c60d15fd011e7028f4d03de474c394837527a24f5c365840125822cd4825808f008e29ac19283cb1faa005ca184fd5959a45ec1b68b0d20562cdca5d928b1cd538160f787290d6a0dd417e8e049f1b2cdc5868aff0b8238c46ad90c69e7b22ac4578b3119162b32788c6e30dca129c25281c5037641f2777caa5159928965128afe80bb02dc05c803700b93b5698d8fac9a5f2c34570805115fe1854591921d15e63b348a38d2f13722c644ec872d218e2cc2764c8a11dd539c634c869f03c1368641d8eee952b0bfc1e349638ec6154c3b348fb8fb639c208bc2ff11f6045c3598baa91f720f417f803104b631a41e0841f0572413447d8329064a3ed441c896303961c3435c85d9004a3b2407a850c92c700c417f8fb51072174c0e5870d0d72258c012850d1d9123ee17f8c69107a012474388fa822f0bfc54a8323064a4a341e083c70286045c0194a959b4220f417f8379165a4a3412e832910721ae4007804907862a54019848516d12a560178428822f20f402481172d7e03e42ec8659152a4cda6d0c2ff1d020f7c1c5928d064a0f0450f83c7082e00cc024811723f203e267fc37b18592c6e20f90f6955b179c1c8806f019d245e41e84cf2aba4e7a2ded2631d71108e87f8acc85d7185457f859305d620ec395838f17e23dec00b856b25d2108c30694552d7e12cc26693f92332562c1938697035648542c98b192eae2c6c27044238cb2196c2de95eb2d2600ca175c83b0cce0bac48b872b0845245e6d4804d2a022ab476a4597805e00c421342eb90022bcc026866719fd07962c987e9159a15ac0f283912c2a1cac3918a8700322c64bab92a3170a285c8d98dc316561dac3c18781122d07962b5883b0b261fa4566801714d62c244ec89d713b6279c4d6893b1322285c1758b192eae46cc6d08f311c8e166c5958597150e1dacb84889b03561cac1c781e485d720ec56687e90e461aac7298a872e9e0e3c0e387af047a51f41754e538596370c3b58f3c99ff34d473e8ecc99a3014465dccbb214d21265988b1916561db44244c27839a01d45e74ba593b2275c4d68c1524922e1e95c910696ef1e047294b2d878e0f040a18428962b2c345668b31161315ac9294afb8bc64f1c2d38f6f2b492b761f283c095a32c8c5668a9f150e19bc55b4ab5937226b45719703278a579a559c83f05fa0de48e5802d028e07ec92d40bda3860bf4a918ab3239602f4023951d24223f5425286e695671aac65b93510dc9219e2f088670bb21c8c41e92a70dbe52a20bfc66902fd29362c091030b363f8402c8057221d290612e9696941722c4a8b49718d463c4244ec6572229208635a84cd2afe1954a2e8ffb2afd200e37286e30392309a257c8410d562e346c384ae8e274f843b0915309fa00ca386c28d03951c26aae8e728e0b1c948b544af99a21c22110c83b0e560884a4a8225095e1acc295931f1f1912be0b78221292a08941c3872b107621bc60688af0d6602740b687050a6212bc181800f091213342f644af8f360094a4a876b22e20154570932b2eda2bfc2c084af0b391c160b78221292a089441d872b181a22bcb84809d02da0e1c41087050646415c14687ba8e0b0154995976d0e5620ec437876b060601cc01087bb1b0a122c2f685af195e1684257c9ad05b32914651422590761cacb8486b302da03d4ac58839001e537483d422182de1acc04e816d0ed60fcc5df83df212a14ac110883b0e56303422293d707be0f2c1c3886f115e5db411285af002e3ecc0d58b19195e2bfc24d85810b3626bc5c28f3a844b3b3459b8ae3044a09ae52289b92d922bca0b7c6b3013a05b43b58141212a01841e58bbf07be14ac0b7883b0e56532c67f826b05b21ef438a84b317490b66995976d2c1a2bcc16c8b2f162e2bf49978b0a85b3089452289ad198909ae35982219bca2eaa0b7c061177e14ac1ef83cb02da02740a090950ed608846f2876b02de09ac25795af05b112be5998b17231a4274425882b170d09ae3b5816f00aa0b645998b17109628bc4f2826a85b31dac0b78e89111229144f38c3d10962c54135cf3b0356575a0b7cadf154621dc0b7422187be2efc28983cb040608845688adf10ea05ba110c221109628bc51a89e5182a259450b8225165e2c5c57e918d156a339479d858110fa5774416869d0d3e4f74135826f07520ebc3f987f901b60374152856116a50896526888884432ccc57d8a4d0b022cb20b7cadd15be0316520884a80c30e1c44e8061018a003c1809392818b05bc44e816d013a050484a95850d661dac2668483018a0c641108b7b10761da41128fad2b5e096cb5d4225835625c2110c6b30e1e20e2062c16f0996120c266889d013a050484a816d070e40ec11087dd0e0a1c4c0198239018a2fc47d68ae3100508861c3903b02de))) (q (q (ReplayFast.packedGroup 6 0x23c5aa808f15e62c3468cd4c90fef2cac3fb8b30977b128400747bf94222ef495a808f05c22bcc24594c916562cc45918b190f7e32225dec5e32f1d2d562ec883d1e2a21bc583c395117115ee0478b3685c32844047883b0e56380467685e3002e421c68c838f25d21ec445c96cf05c208f40d5857b07960b4a469cf770d990b4e5958b19166e0b4c67a457b8af60c0c6d8457b9df2070c0078dd50af616ac23e8609160e367a2bdc0710b46009c5aa857b11a50b8622a8ef905c2085c1918bbd065646646ea91229df320dc6d8904a9d4b2ebc38c4e039fbe1692700c5e72d1d32b61cc85e921dd2846028908700e614d42f493d88e0320ec8294535811e56c2039c0510e56421c67687012096380403989bd0bd901ce3808073195a184a039c051210e1cac41d85351baa008c0398a10995b014438096bf14220034700904b19da421c39592cd195a17b2508d1991422003a700c38f00a233b441d872b1a32421c33d801725d2003c3048dd589fe14d2380c38f00a233b441d872b1a3203d404783030e0219ec45796b48e03023c02890872b610c3e41b81a186024c92047c1a100a220ec187808f114210962f48c94811f109418781a100a220ec07a8da5070a20ec41b904b011e0d4c1aa930f0e020ad48958426884b0c3c0d08051084a375439196149bab068418784252a1252ac028905716562cc46ea937715c137564f28a1316321db46a7cacd161a3be45434425a956068407a9059084a15565958ab710022a7c1788554884b0c3c0d08051084a37041cc91928aab15545984425ab8e068407a94ab20b22cac5988ab710022a7c17884250aab2c64bab9450884b014441d87230d5643448d6950d1e9618242aa8fde861f52ac0d08051061e33b4ae38425114217b45988ae11a6b2c3417581e4861f1094450830f034252ac5dd4ced907646f2187c30f03420144355958a884b331ca5581a100a220ecae380f52e8e225444c828f2d5a56bca8084250c762eeca698c49900234d25ddcb3115c22cac5868a6b16323124543430f83420144825830f107603d45dd8de510712eee0d08051061e2eec676800d20961c8c41d883903362eda676c723209620ec00786111f5a182408c87092aba226426688a10cc52eeea55830f177638046ea889a98cf008c700845097770c3c0d08051107603d46f28f510342014418780f51bca524a5a1cea50c1128461c78b42861f28440d0805108a213fc1874a11a9560684028883b0a5614d439187b51c020a3c44c8863291d14d629a968d2092143a3abc4cd1cf114d62a987e32d4a00b482593c0834306842d5853511361d5c4b3c071183d1fde5088b228eaf52ac0d085a50bce005c3ab8bbb10c214d444d85ab2b5e14ac3da828d10ca0a2411e8857114658e48e08e031a1a319c6f64535834216942f380170eae16acad78bbb10ae21944308f19114652ac44983212c72114418b84ff1072003c0d19493047242cc6f641a18eae2eec45194ab2bf2169c6ed85e710c2219442b8535094e420ca168efd094a005c44d86d5183e1b8441c80eb001e58ec0d082391bd914d63ab8bbb2bf2169c42b942d29563fa47d686091a9e1d5cafc85a71fd218245dd88a11bb63eb433185550ab2228c2cb85350c7650b42f3914b10ae219443080d521ea164caae8e79106e1b548248353113600d41e58b2b295e2adc65792b914d62a7c3fb835f00fe33b44b350f58eae4c245dd4efd894a129c3558efd2d8a20e40d095e4a0b352ec02694ec98cf003c35a85ab18ce120c8914dc187325daa6d3c6751ad226d261fc8a126f5307615a81fe97ef2cc459b8dc116312de63918b22968b0b04b898f30965f05cc32b868e96173d8c3108b791201155e34c905886832cbc5658a6916122c2a0d2c87517ed013e027804b0d5a20f4a55804d234e21842ab8c7f1b4a17342e980a186064672027c04b0f3220f4a558c7f1e321c8c35684a5206e013c0078307034a02843b38763005a55c2025c83d1eba0d0450285d918fe066c02585a6940b013454743418d5a1e647ae86e3094611fc1a049818e62532c4c08a050d5e005c39896c7071e400a502c9811b4e2604591883d21ea079c007830918fe28145a281cd216252ac4c08051183a1cc4a6581a70b5e32bc57f8a6b16622cac30a8b15187e2d9287ac981107a30743988da7299620f4a558383002e08ec9e582ab1f424c640074da78e62532cb714b45907a1cc40d38b0c93030134355883d0e62532c85894ab265e3bec87a8b4513022a3c58385d51b4e47940074da79b4e00bc89e532fa1621cc435584cd038e2eda992c2fd06064fe47a54ec78d660ac47638fa4a63f178c82d886ca11712f48458ce29d0b0d4c1a88e85001207ea97bcaf30b0e2bfa95ccab714d65dd456652a38d6a4f02924c69b1655026604c800ea43b5bfc57051f9871e0c92693c17b116211aa619c02d1a4d0ba617e8353186604ec0bf427d860a1184174827d07810ba618282e9054e0f028f0c2dd2865461e352897f031e1be2859d25b230e2f3a853c6b323c13d2e7a58714919f233c5844e998602429a5c8c38d1721112e450844a9c4720ecba380170bda22bc6acc6ab071e071cba7823d051242ca341c83d1c4621ac2ee88b8844b0e2c3559615002e46b40e3974f1b0a5b3c1128e992a1a2c1c304444f8bc2) (ReplayFast.packedGroup 6 0x19641a80530f3a42543cd87990f221dac03291c10dc21d0c41a8669221e20fc41e932b15c6019c5df90c1053222bc766976d166e09ac443429988d63da42324067907e5752032d10f107e1e643c8885a80a74254a7280530532019c12b874300e2019437085a7106a217c1934067853253943ce86ad10761c8c6c3806706060e2c606928f2386003c2858d6e8607539414c883b0e460c0c3cc879100a622e48bf8bfb14a61b4214cc799166e014c3cc94e5296a42543b58b35109628bc60a8889110e0f2c1a482991d7a019214cc29926850d26a728b350ed61e64a5a83488533488ca308ab880cb1ab40328298869333741a3c053161a539484a87992d8601943a1807123321b845e185a686071ab4181850b24321334a2d8b4d22d90c0e3568841053320e47c9919682ef210c78f8fb7001d03ae8778b0717b9019e28487db1cd23742029d4e502ee0194033904900be04b484a879b0d5a1d0c03886e100a6003c18091c31f260ca44238119068e0a64308405380e203ac1818d872382014c1a4884682ef412459a81772092017c096879929ca1e743cd86ad0ed62adc59b884b145e30549118acd19ee2a1c0e395490dce5434ad7417780ce2b84579876b0f221e64a72904900be2cc433385f5166a213c5178a35145a305450b8c8d156e2cdc59193ab1396573490d864b02663c2a033d09529a6193c033860d0a165792033d04900be1e7484a879b0f321e4432795cf0c1a1c7408a9313116a019c0bb883503822f020bbc64f0c1a00340bb904d0bbe56620bbc4d30ba9019e3568307257d017e356805f00ce14243ac875102ee13444208f9289a300cc0f9800d271220d40d486dd09a21c620bbc0670f3a4c6a033c05f0d5a019cae78cf080cf09648b6405f8f3a539484a86ad00be580cae78065001e03ac03386110c1a169c2d5909726361d44a6886db00663e94a7f8ea7106a014a032c50b094a496202fd0490f3a5394356805f001e486428592df0c76193c60987dd00ca12cc59a8ae115e64084425406594321b6c38c405f8f3a573c84a80eb0c1a194c01990490c9e18443a8800b0f3253943cd876b0d5a01942688fa515e22cd4327863b01d621345178c15166e3a2444483cb195205dc02f4af186b60c0c787406581d61834329864f1b0e20d4421806500a602940bb90c11d3a04841e58b35167e194c327863b15e23a247354c8f8afe323c42750498f3a425435690490012002c075860d2b9e2bec327865300a220ec39194fea0931e743569049001e486428592df15f6014441d872326de45b2824d095209201440388310a0930c043568baa95e32bc403a80a52052404456f40f181e24c0c5da4f779056209c44385950d893dae9f994189ed30aac9de4f5186ca28d4516833313ea2d74646934d19f60214415882d093e3d9c77ece4f11d13a863558725013a41a265cc109022219ca556c16d2e9d0cc641684bd0b0226dc4f895cd17aa16e464086f90c9200fc19882a31b9d251e00c8cb890471ef464440a7907a0e5c0bd894710463a82031caad0722179c6af813b00c64d7c0534d1980de54f2649cfe9192533560648a3b2305324e51d91830ec12fee41d872319252e9e41d923494cf21d44d489ad12d229142fe85ff220e145406f83d71ed50246048904a8fc317848ef45c9801a13347b4430990760e142f08f41168e133c2e4814b061220dc5fd45c98fc21722184c5e1168e133c7a0814b17f62e9c183830914cd26961f984608b934fe42e489a49833052c9444bbd8c2a126c66a4b55a1622d52434c05110de1b6c2d245a990de21b443480510b26023c59b8b0d0b5236d492687f724c60b8439b45a980a228ac535886f10da21a4586808f166e2cac56689a705fa419445c8161150e1cb4404836900262c64064958124be16a2434c05110d228444558736934f2c8c02889a7106620d441e8af32e3a023c59b8b2b2dd2284458c8b0d00d301a4b0f95b4934f2cac59186a100a2164c54f808f166e28ac00b8d191632269c1709793142232bc83b8bbd190230644f8863b276d269e5918051145629ac54f89a7159934660288a2b14d6164c5918a9f159a023cb638a872de242243968caf10dd2ef60288a2b002e29ac2c98b23153e2b343698b31177a1cb4b63886f150e42246574bbd961a01445158a6b153e2b345918069134f2a1c84489a715e5238e5668161150e0da40478b3716562c6417e83792b02240400980b900aa5402034c6ed1632375c02887bd011e0b843998d3300d217642f38af3002e2cac59b8a6b159a0e3cb6d88e3153e20fc17e958113e2346468348e3871e058459587c90f96023c9458b370dda2c646eb807f1dfa371467a92230c5a18bc1e583d7156e236ca4a962b05fe2d4406a95810c8a102c4714069871e023c37680510f7a0b846998b370dda01445158b1905c21ccc437883d15e620fc41a8dd7165629ac54f8acd1dfa33d41e585a50b4e50b4a4a95c100d22ef438e4efd86be01fc59587c90f964164522895913724d644918b83067641042c596dc94230b843998a110bc622ac6eac38f10e134ce399839522aa22b41728f270062379a68cc1cd216634cc6c3477593fa1dd4ac0874905fe13a46f247bf907a1764bc942e185c2284404787b10f7e032404792b5161a34646d8cf1915e51efe50882e10f7e)) (q (ReplayFast.packedGroup 6 0x543a37fc5dd0aae1bfc6ba8aef1e3212ec84b4aef8bba1bfc4109199197a425a537d11916611bfe2ee85a50aae406423e852d233229bc32a86ff29ed29be2ee89e1107a42ec6208a6f215d155e2ee91df0bba20f464a88a1272e155c70b913900324edcaea8391012e3094954859715dd4ede89c883d0bba385c64a88a1089e5bc42dfc2ff107a31fa2abc5dd107a3254450855701ea4edc5538b3715c25d5c2df8afea76f155c07a85dd107a32544508b3127672b849d0d32b166e2c64591975715fe1a6430f8cda8aaf58542ee883d192a22845988ab7296a4e8439b805115c2037c54f82f1166e2c645918aff0efe155a9d0cab70bba20f464a88a12c2a4e5c598872b0612446659b8acd16322a7c543937b22324a7a9cbc8af1e4531ce3e38c72a713009c345852d0b494e0e15c9566a3cf161c8f3537b8efe488a9b9c35b10d933366668578a04b187c49e4ad795ae2b62526c61f14993a16ba391ad1e9534862ee902498b31cac62c472796322cac54f83bf0e4e28ac81a883f20a622b41bf8c332a3217645918af3097a375c17e80f7083a4c4c69095231d0a07345e791230146544a742c4bd2c3e316a07bc2fd15e62c8c1bf883f24b6309474281cd03f6065c03a8e81211a03dc97b536f93ca5e24362536d9156178c43845b78b0e192403e85b68073187c01c535d8c5e339a9acd6d920aa033a90bc8450cae485a9a8c6f905461bd29a6c377211d4d0e80f859b05e60bd44d788bd132644c282ec0231b6b15d482e4cb981924ad21d1c83d0bb236d2093c63d0c3228bc5168a37182a32344ee888b04f225f42c385b7197219cc4bf85ff024e00fc46c83a328054cfe2c38b4aa59b21049664f8380fe3e0a99bc72922920b9499286b51bf54cbe4bd88432a1e0d2c35a871ea64b1ca40f78718a26b2ebc62a87188e130de436546a991622ebc89a8baf00660b7440d409585e61aa2048c84128ba173404a80910e114c6e172881c86632fcc198520785fa481a98ccf5501f1348641f82fd1a42072a989c83f115a1b2c17e802507e20b8ca4f8d05037a05fc8e590351b254c264588bbf08ca118c0bc82e3004d4ba6178836525f13bc64198ef0a59b175c26785cca57f19c4339851f19dd3f663e287eb2bea3f6295ed2c106a1499e392812c968f177c5a352638e520b948ea881d11624bca618c17b116230c292fc05302ee30ac37252358e560bf4a0f51e59c9e49c28dec5e9280944062f19100a33b2c248cbcb9d13b505de35981768b5b178c18f85aca2ff102c0aa843aa27f0de4a9182fd064a0a2c676928f0396376c872512386f20bf41a88bcf028e4c52872c37905fa20ec0fa90e4a1eb0bf441d965310721ad4a8950e586a22f3c868c1470145430e7469512a167178c85d8f1913c241742968d6ea1531c8c5474f05a3322eaa5cec36900261aac4668b9d1e0a322a84ec21309c607342598f64a11701e402b859f257a02d2770c5e9107622bc77049d58356322a08ec59d00aa0e44a2590a9019e053c08e80750cee5ae44ea4bcd8e5a2f32844d50f206d41ee80196a12386415e35795129adb186431e8d6d228d412e2f3886e8de320b4378833aa04315e4017854b2b653e4e41388252c92499a7b4c56b1a161fe490d829b11c93d3e24d87830592391c5098d0896871144b0c850316853d063c181b11e753cf62c08d8881bf4aa467881eb202900a62c088750bfe17f400180df005213d25cdc84b17363a5a78fc6331cd3016469e403997e600e48814ceb8f061e043f68ceb21a6239a707c6b50d6e547237fc6ff0909382e84a88029b0f05cc3484d7382da41a26b7c5790a9219542e64cf18bbe3d0264fc699211531f66b9859c8e8f0d743a34b0b80b22c2a606c35f1c1d127e416849e969b003483d4b1b8faa5baa583c62918f92bc61968f4e95c7466489f4221a10e0882567c307193d046e180811a9543421c5504ac3860a2c6a07cc2fd21c903a68c0808e801f03a400740e381c6003a024c049001d00d601a800e8017002c07c40fd801603f2004c00901f1028e00480a294fb29f45308b1d19162b0a379c3690de52ad630a90c28c3b160430e84971b1121961c389a490bf19240428f3690b72dbc63f46d1823a045452046698b262cc42f18f8d195d13464158d428693382c68442d988064e5a08dc1c10351019e6c394ac80cb1ab4adb80670d5a019417f96e90f365bb402990952a86046c16c8ae317ad0c0e34688650d210b6603885e30b5a54a208dc6ad00ca1e6c03395432dda014c3cc8b3715e62c3454f8acd144a29aa033c6ad00ca0bfcb74879b238a1e64029932b212a1e443b5975b07163a04334832505320154457976d29e220f47668ab505b1019684a88eb00ca1e643c8830305fa046caf08349117245fc033886a869357541c7909d0bd239fa08dc799166e1e6c5df838b06060bf417780650f32014c995879d212a1e443b584d10e621b741958055023641f4457976d069113461c5932b10d622bcbb68887148a26b45df838b166248745918a9f15c2167402a954906562a1c0d581d709a229acb0a8ecd292113464ac893b06c60844056833a860701943cc805326561e6c3c8876b0d5a5ba40338f0f10d60c0c5df88af064a5db402a8b370693221c52289ad243a2b3a181d6e92b6e5752135cf3d14d5019e1c583792ba9) (ReplayFast.packedGroup 6 0x155c2ee8a6b2176004c0268acd09c622fc55b8c8b215a12cc02a81ab07961f7ca1548ffa0b201342aa446f80c6228459886d31076178c4368a2b20b50d065958b310da61c8c58c869b0eda1cac543883b0f861f04031808f15fe2c342b58bbd15c20b4c7668af325ee28ac53596c9137626e450b89d90ee6082a169c76d0bb215ac54387e114d65e1400984b309ca264450a81011a9d018e83b872300c60b4c47f40639656018c59b420b8c7a3ee47864063a0ee1c8c58c869b06825324395801910761bb482c8b3105a62a1c3e087c314b63ae4ad88b0d1f1a3714ac98db90ad629145238a490916240c4c88a1713ba3424031820d041629ac237943f1315296e57f8b1914b627ac4d8868115c24874bab861f0b35296e59891b315c21a062f190ba86832cdc5668b3120ee1c8c1a08b190e562caca6480190f821f0c1698a8715fe29bc54f82cb156e0bfc52d8dc519ea188c1eb868094b72a7c5228a4713ce26e450b91b31d2e370c570848b09b21bfc0318af325ee293e3a78a6a8d030d746e28cf50c4a187c1e588c511b62b8484888f516a229ac0aa801322fe43ac02e4341a0ee1c8ca64872b06822c945948b1114fe2be4562868116090d0659890770e461cac3e087c306822c321a4c01306d20b2c34d8cdb1b8a126424d8a451496279c48188d1240a41840d888c511b623d45a8815500b90d0682c8341150a29dc53d8a710c321a6c93b926914e6292451589dd1612293a1a0d4c920b20d2457e8b172dea2b2c5de856b1b862b7c50a8a1b143a28ac49d899113ba234489d8a6919160d049ca81b10c36185c828940686930d2457a86190c5e18b43148a2b157a2bdc52d856b1b860da40b08013142a284c50e89e712063054468914f1dc601721a4c6ed06922b0455e869b177a49a42b58ab9148a2924515899113ba29548638d4108de19044c5434985960d244678a5f14b61a06934856b0d010d261658a2b0692473283bcb310da71b4c59142d385a62cc43698b230e461cac92e95b085a72cc43698b230e462c643958b3720b241dc87a9035070a0bf4631934d1a320f2c0d582d298c72cac34d8b3115c220048d98c63170a0f2c5238cc2a1eb2cdc5958b311a421bfc57091b30c3e2e1457f8a4701ea3d2281acb2b16321a6c59886d3164640d442482fd06f243968729768a06b29ac543801316322cc43698b23166e2cac3de90350bc62b34165836905fa0de487285a52b02288ca89848b094247b449c898f213941de5958b310da62c8c3918b190d362cdc3b78dc52b262914bab89e70d8e06ac1bc90f52a4523fe5988b2b0f861f0458c869b05c22a1c0478b370f620324a649059153e4b9c65c85ab0b4a2c3402a90770bce15ac535801306c602d4480890511fe240c4f28c15142e264c5ae89d91a061b1c44488871a121dcc2728fc302220814828833ca5cf0b84047905901ea56c455b8555217a29ba92ed0f52a01426e0bb883f1f6e3fa42559511211200947488e8f2c0926f641f83051d0e26f27fec37305fa0c94ad7850b0a0651fa7d9cb37109a28bc60a89e5156e52d49bd877f1f66222454f83cb16460bf461b8acd035652327d9c84d145a2d745178c1513ca359c7fb877f11120f5459182f1186e1f1434c964911b62374a23892b2e2136be55b8a9f296a2c64598884d146a285c4fa8a2f182a279459b8b232682359c7fb877f0d324974b2487f31112350c9f149bd907e56247db950329f62b0c308909b00664c3c6d747df8bba20f497385d30cae1f7a2e4c7230b91089611285d90bc2005c43f905914d64934ad894cf110e1c8c3558a4913ba2c544de839526a6071c8348fb3288a46649138f9e937b17845358225166215ac82c85d9249a221c52489dd0cee05746a0812b148e285c5228991127621fca6795b10d561c8c54f8b2b15c217244de8a87176e2bfc1b180130ee606ac31f8b45042926f602887230d5626f4047883b2d7a182277ac7231de910fe57f85e114d62cc42ec85e10bba08949e48fbd091621fc995856b15c25d5c90e84970936040c31d843f13b2291433b8b151116221c0a7837f07961dac92686ad0dd21b8c4308298887f2a1c00985d915c215ac2f089ad1276264488184e500aa12cc17e8379284e25bc9f283270356584c645950f159a122443383f3087d040e6a089d913ae26b460a897d1116221c13c83cb0bfe17f408184711ffa440c02a896ea7ab01549e24fbd95c216042cd89af132629ac5438fbd16614f262ee8b0ca6033d54afe803284af43a412b42258bb21774980407384ae1cac00b883d071e421cba388b92d9e0894a2d807324321acca0e50e9907a1acc41c91990342142c26690e92ebd4f161e5896ea7831f443b14b8f971e31a4aff4b8f81e62e3a5ffc6f717fd4ede1fa829906454e5e2529198a2334a7419350b38fe21fe4137829b1c7142be323864911d121a61bc883f1aea21a439b505783563dfa760c4bd1d8136ceb288db30a061e543a2496f85fa25ba648cc4319224efa80cc6b120ad3d9641b9199192b12943744c6d838a08da577d3351bb51bfe2ab883d0dfe42ca42cc5dd107a4b9c2e98657266a1f7c42c46ff8bba27842ab8017107a1bfc97385d30caa195c9fd8033212e4cd41bc82fd18da2bbc39b81f72bfa383c9c18f6495df07ac9e482ab0466070c0dc80270942)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x48744508311159a069c28b8c3f0e461cc45918a871bda0b2c41f8ec9090229aa28bcb3100c62c645959059009a2adc34d91b30936278c4f589fb13622ecc8e4859b0482091428b84f10c4251ea240c379189e4a9c2ee81ab15e64ab45d08c82834f069c7ed84808aab16e42598e84834f20f40d3448195e62cac58c8b310eda22842c9921d15fe018c82c975723664b6c4f189eb164627ec64689b110764724a1191bd0bee294cb6443118b26555c85e88ff16562c6434d884900aa53d20f9c6a11906350c5798d21153d03ae5958b310ede21fc2c99059110e187c57f805101ea20ec7a490f7217a0e2c3918b190aaa0bf46314063a0b22cc4595874110fe1dbc53b831115c2018c3b98ca280c703ac1888ae100c62cc483b81f3165629144f38481150e33b42f48e2326ed120652588d1148a26e4075831115c207cc40090590f7a018c59890770e82272453b8acd15e620ec94f8ab701ea2bfc30f84810e2a12cc9788b192272293a240c31115c21d044e48b311496234453b8acd253e2adc07a8aff0c3e416483b81f315e61aac9788b18862341dc07589c909020bc4188448181d61ef40318b3120ee07cc3a089c914ee2b3441d85e317e22a1c196871712ea4a7c188cab705fe4ad41888bab090232f238bc83b0bc621bc1c88a6b17e22a1c4ac8303039a1c5c35b86b52a260c4253bc0eb20ee20ec03190f694b700c47ef49c981d641dc41d8063153e27241bf88af10d527260758a9f0e8221fc59581f320ee20ec59880630f7a2b347ab8d7514d6178c570801706922a1c81a8b9d148e35dc3b9cf490c3e377a3a0c0eb20ee018c59b88a11f9e1d045298a9e8e830cb40758b3720ee20ec03188a110d646f4535977903e62bcc5989059159a01341c78ab70aaa2a1c5528b9d12b511be7e389c9136d082e1b4801302c215ac483899501723cc402a8cfc81d7082c0f9907710762cc40318acd161a2bcc2b580eb0ee62a1c3a089ed14d6058452988b9011e2bfc766846f0cea465c58c49ed870a412a3a0c773150e03ac1058acd153e1d04482ca2b14d51d061ae8b3105962c340f98af30ad60584009807f0e8202dc0478905166e285c9268d088ee703ac58681f3166215ac1058acd20ee018c3de8e01002e29ac0b08349153e1d046ac82e08e832bcc97b8ecd1b4d0d2641d903f18b207bc1c18ccf106e0d44142912081d72c340f98af3166215ac83b87bd15c203ac0478aff1d9a34dc86389ab13b22c644dc8d8f1df503ae1a4820b03e641dcad880eb11722fec2f64349961a082c59581f320ee2cc40319059150e1d0404783492b611d064008af315fe3b3469b90c713ae276c4be8a170bfa1d046a74349959a20ecb6188b9233a2fec535420b83e641dc59880630f7a4164216820b06922cac5868ae1150e2bcc3e187c10ee615acaab86ab1df65b0c59b9225096635dc4c789d7148a13946a08677135a004c32290cd1f551dce031907703e6082c41d95b117c623fa1a4d0771076018c1ca912b03e6082c4008b31165656c444b8ae12e562cda105c1f320ee20ec598806304160e54579912b166e49340b6834505c23e321a2c6ab20d1082e1c5806320ee20ec3de8349068a3bec25981f3166244acb5e8b3716562c345358a8715e61f0c3e0856b002613944c9899113b628543b9820b1f864e7457f4917aa260c921a4c39720950d165358a8703e641dc41d8b3100c61ef40098b1916562c342b58edb07162cdc16987150e2e12cc0e684e5131e2634ac08b5d05de0bf4181caf32d4e2a7a169c8370d6e1ad4a89972e83e707cc1c581f300c60b4c45785dd10e10b4e03190771076303c0f9912b2b6207cc03182d3072e43c2169c06320ee07cc41d82d30716303a169c06320ee07cc7e78c110d7e16bc3768b3116562c3459b889714d62b843e187c10ad635dc5228a47149226b450b89dd1a8219dc095815d11ca237c4e7864d0b0236fc7f0848b11b2183c9da41f3a0ee20ec598806303e6303c169928f21e21774181808f13022bfc5668ae1161a29ac543861523390c0e83b81f305a64a3c2ee88b9174d0b4e0f9806320ee20ec43785e10bba018c83b883b03e6303c5988ae12b6234d45dd41f385a60e4459590771076018c3de8757166229ac4f683490dfe1aac38b8917199a07cc6209097068a4cd409d830283e7405484b81f32a250d26031907710761ef43ab92151662018c59582d3072229ac4f6838f150e41645708b37159a1f043e18b190692187c87a92e715fd27b659b88b91e2a225c6bb8d5b16290b4e1c88b2b06b641dc41d8b3100c61ef40d38379071e2b345358b0d13da2c641698bba93db20ec4c086ab1df62a1c38b84b3039a004c2b584e517be34aa45fc6b50d6e544a3efcc2d22964352307c2c70f0e34221a0c9e517e6183c364413780fa04da031c063011e2cc459586d310761cac3918b190eda1a6c1a087df11423b244c58ae1243a5d5c1bc82fd189e22fc2ee90e493173b24450931e8fbf0d045958b310da61c8c58c869b0eda1cac543883b00c6023c57f8b0d0ad62ef45708a2b14d611bc5798caf2a4e353c7d18a1488df18f45988a87015249ac56688a306fe0ba617e82e9276e10740bf4341953e2cac59886d30e462c6434d876d0e562a1c41d8063011e0d042378ae1243a5d5c8d989eb13da26544a088d111fe) (ReplayFast.packedGroup 6 0x21fc35f85e30dfe2bcc188825d0b4e10945918c890f7a28eca894425954e018a188c0630d7e1bfc579848b2c3a1ef46448aa716450ba60b993e685c3122c35f825b2c3a1ef43ee951e84a321fc35f8063104a3a2499580f52b9e4ad437f848b1fd22bcc36294bf13c600cc5e4825b2c3a1ef43ee95b5164508968b488ee83e752ac5ba8062834f3b7c9958b75156d040675987e481d74fdc1e0408f81ea4caa031c0eb148e285c52289e716562cc403182e9044a2a1c0d38b190eda023c59b82e11d360d243409756811f2cac0d38b1916620ba40758a4512b2279c0268ab7011e22842128a6b23662b8437f898b0d022bcc7778a9e811f2cac59881a71632023c57f869b0eda2c345de8100834f089454382e901d6291c50b8a4513e62cac598806304a207cc0d38b0d09023b6c21141a784a2164c0318b2b01d629144f98a47142e0ba41128a8703e6023c49d8b311142069c18884250e462b343b98a6b06f2275495341f396622cdc3b782e1069243dc0f98b7886930d2459842519662089454382e901d6291c50b8b2b00c62b841288b370ede0b8434083499a162c32170cb311a4a2b32128cae111d60ba40808c1f0bc622842d390dd10d9089617482e10d9e0d240478b2b01d629144f98251044a2bcc598857b0ede2c344d687410fee5054a434349965603ac52289f305c20ba436782510e62145c1a442518e622cc42f185e90bba388c128434996622bfc17082e90d9e03ac52489dd161a170411290c715e508965868b370bb208947bd94ce85c303ac52289e716562cc40318b1905c21db457f834923662b8485886ff166e0694586434985c22cac0758b3116320e3c52289f313ce0944395976b06922cdc45085178a2e04021a4cced16621db443f91b30cd22b82174c0eb148a27cc5958b31107620f4128cb231d062bca075cb2b1662018c82c80eb15c20ba42f1825116321a6c1a48b370f6216b441d883f107a2c8c54f8775150e14d46a18b8b13e232e44f292f7240a302c0d58e81156d1dd60758ae105d2178c2d689e1107a20ec41a825114224bdc3ba88af07f24774012863b27111dd60758ae105d2178c4f08349166e2cac5988f491c86577c1e58027256a169ca4a84a12a2516b61288349166e2cac58c869b01d62b8417485e300c642ec7a482ff0a6a0e3c67686ff2b022c8c57989f1190114d61a48b37159a2cc41288b2b1c860f5c82c8b190eda221c0888f4905fe1a6c174866701d6018c5439339142a284c4f389fd2b024814b248ba906f206bc46c863509e217e454f88bd05ea248a1a4c2e901d62b8445092b511325b34298908284a30ba47ed8b2b16622cdc3b780eb15c20ba42f1806311d60d2485d8acd0d9e2a1c29a8d250e461aac9479139142a28744018d7506b629ac49d88d10b5a2a7c009929f196e34ac55b84a5094e07343db952904a2544a367c38f1cfd14d617480eb15c2178c1a490bb2de21b3c6ba434981d62b8447582e90bc620d441d883f221e4f1cb7883f103925482174c0eb15c22cac5988b0d02022cdc3b7834914d614d43a0877510760ba23bacb31150e15ac009806316562cdc3b78d0b142a264427284b309ce122c4f98ae10eea1c8c59186a11a862a7c367c3790d9e36923bacb2b16622cdc3b787750fee36c23bad6bd196e3bdc0e08cd28e832cac5988b370ede2c343988b55071e443c579886b0fee22e40b683448a6b0d245358b2b166203ac0808b37161a2b840319059163249a457f82e1150e1a6c3b787411a16285450989e71d2e122c1c587430ee90d260758a2b15c10ba63fb883d15e504065708b2b00c6023c1748b230d4204041a48535150d0d265958b230d42023c031834916461a845989509159a2c8c2f38b0d13de5e2c54f410196560ba459186a1011e2c345708b3100c629ac29a8a870fea2bcc657883d02021d023fac0631662023c59586a114d614d45438aff111a2c3229ad0b106932bcc97b8ecd1b350ba60478aff161a2b845958b3100c620ec1a4872b0e462c642b5876d0a6a0ba450a87f5057a2122433c07d00f22d4a424c8a307160fd4231964108d50ba657088a31dca29ac58689b9071604041748caf2f062a7a29ac3490e562a1c0318a2b0a690d2604780631f9e0d2497b8b55150e585429ac84914d50d265668b0d166214d45aa8e01002e2bcc7668a6b0ad605846d38a9f07060d2466782ad2c8914d65868b31150e14d441d89ed14d61d063a08acc90932b345868b310e83108c38bc20b143514d65438acd161a2cc429a804d2c2a52bc5359395041625e229acaf31d9a013451592b881d72cac07585350e2e145c3a04773809a37b228bcb2b0ee62c8c3508593161a2cc40319607197620f44c08a871db62b3428b89ef153d1dce2c98b0d1a6e2cac598806310761dcc58c8849130258545438a6b233a3b6c5664849961a164c69b8aff15e6431c4ec89db135a285ca11848b1fa23bd23b9cc6116191d065868b3123f62cda38bc0eb161a2cac59891fb0af514d60758593090214d459580eb09022c6434d8b310eda2c345de8afe8903164c2404517961a34dc5438b31159a251c28b44818e4601448c68b0d1a6e48743988a87299e2c8c5958b3120b2013455b8c0b153e12045668d2f0a2f1bcc5354481907a1cc4433810081d7164c5958b3100c603ac2bd8b3715fe)) (q (ReplayFast.packedGroup 6 0x159447c88fd11b6237c8a182a1243d0946a558b3715c22fcc60a893d156e03d457f910727aa440a053ca8714d6004c02f8b0d0bb2029c1289595273e01d431d83a3159a05841408901120627944ec8441295619cc2e08f1909761cb46ba44bb89162cdc7f48e9b137a5802220cb0d18ea2cc21d1d39f0c761764aca809f0b26017c586883d1de60dfca8c88a3181e2cc40318b370ad60e8c9f0928f0d663e9458c958928b61dfca5a85c11fe90e8e02f8b0d166215ac031863b107a16bc543873700ca1ab42de95890ce227644c88f3110d2122c3308e930dd200c42a88fe284a3029c2ec8a8714d6004c02f8b0d107a12cc78c848b04a240dc03a84e3132e24241408acd06fe546460784410e6d0a060b08369016d09460538f1908fa1c247a690a700c5029e2ec80a70b49045e543801300be2c3459880630ad6019427286e9132e06ac63240a7af0e029c2ec805f17ba4a3c0b48063009e0e2c45c40a78bb220f4053939f0ba6052457740a7950e29ac54f83630026017c0538f19096617645868a6b107a122c2718ddb132e264c02a84bb1212276c05a80b900ea05842e88acd0c7636dc7c440a7896617645868a6b1e32376c2458fe9097611f402a84e3132e242405c8161159a36dc03186b32aee56bc8c085c080bf2a1c02f8b31295622ac59b80a72202178c5918c4f153e28ac5358517107a0e8c5e6886d159a278458c86991b6a21642598ddb1aca2e5c18e89f1156e045c751936e814f017c59888ab014e3144570805f166252ac59b805115fe187c90e932b1646029c4558a87189e2a7c128883d1a9a42f45e6937314d62b3458c975700261a6466b8b0b04d74d0c3c48fc884a3017c59888ab014e313c57094ab166e014457f861f243a2a1c5918af30a2e12f453592390e5a5d5c6a38d64814f2b8402f8b3129562cdc4558a870bba17a44008a6b014e2c8c028851715fe20fc30f8a5306f21cb49538b192eae06ac34c8dcc814f017c5508b3080bf2a1c3f4806304a22c643568281166e029c4578acd04d6215c2ee85e30bd219ec430880115c229ac2ab8b9d135e017c371848b2a1a166c30f85ad8c122bfa188ca751de909ae135800d014e22bc56687e900c6094458c82810d5a2a1c02f81c106021b94391885510c64ee419180550796047c188806f10b64f1c53595d504a6004c1b4811b039a34ac49f88cd120e25dc7848401184a01d405a43118d5a1ba40068f532a1a4314a44426b8fd2018c1288b190d5a017c188826b01ea5b7c0288c2b1e090c4647593c70392169c37484a52a2509ae57f87e900c6094458c828126562a1c05388af159a0b2c59b86ad15c2487430f826b0e462154431831114d6004c1b494f1156e575481292a7246229122abcacd0b5a2f5a188cb23014e22bc3f4806304a22c641408b370aae0c4457982fd097a472c03a85b9136e2fcc60a8bd9278a222a135cae100be029c45787e900c6094458c82810d5a2a1c6ba86e30dca122c0d5826b0aae44e4188426b84d6502449c405f814e22bc56687e900c6094458c8281166e2a1c3b58065212a017c41d8723227223ac9958aff14d62b8430f8b9d23dd14d6a698afe814f029c2f18c4f04a22c6405385e317ba2c8c29a8a870a2e24122aac91902c9145e54f8af30a2e20ac41792908a6b094458c80a70bc62f743f480630502155c2aa8535165e169481b9335212d15562f1883d17ba3c642528fb72111029e05385dd189e094458c80a70bba1fa40318281217a14d65ee87e900c61ab4aa195d4814f029c53587e900c6094458c86ad150e2bcc4008535159a19a454f8bd72e1a01fc3918b9d13761552334c5ad0e46294a2d6c83f14d62a1c4008af3164612f41bc82fd284e4a9c8e581ab00ea322c49b85b88a6b20045798ae1014e1fa4031825116320a0459b8535107e2f841bf87231646014425e932b15fe187c17e94271566472c98a80752a3a16e44b789ff136d14d640080a714d6094458c8a870a2e2c8c41d872321ed145e5798a9f00fe12f40eb874f211a26fc416895f0605029e3f4806304a22c6414080190bd2155c7758bdd06220e5c053886c86232b8459b805115fe187c9958af3164612f454f8801150e1fa456695d505fe0e44188851712ae2fcc60a8bd927a6222a28bc82d06ba075c24f8b7d0816102447490af0f8a3722188ccfb1a5a27c2140c8a11e0109463f4806304a22cdc45091a684a31fa4543877f04a21afc0318311156e0a0457097570a2e2bcc40092f10c66187c3188aff00a21acc29a8a6b002615ec54f82f106c6404c845869d0d3e22f48af88d907a6234a2bdc2fd175514d63f486bf10fe2a1c3bf825106220a0428b8ae115e64bc430f8aff00a2018c3599757156e3b845668a6f07a2383446987bd03563434ba9953c8a2f1fa42ab85dd2eae2adc43f87e900c62a1c5358013217a2b3453782cb244638341b48d75148a1ef439b893b13221acc84e428186222adc3f48a870efe094443f86bf00c6178c37f8af3256a122c7f484250d022b3453783d11c1a35d41bc82fd11a61ef439b81ab145644fc191807129120ffc14091c10ec9109624586bf00c620cc41d8c9310462c8a188c31110fe1afc21292b515c203d49d0448195c203d49a492f0884b1fa4212431190fe1afc1888ae101ea4e84b8295908623122c3f480630efe) (ReplayFast.packedGroup 6 0x35b428b8aff107e0de402888eb270e018c2d4872d0f6602f440186d9052b40642d5426b907605a435587231662018c1d1811d91d6382a047c05f04162cdc0538a6b00962c64047826b052a2cc43bf811c84d7017c025820b150e2cdc0538a6b159a2c340b08af3164635b428b8aff1dda238a128caf3164612f45e48c8d1a0e309c2dc408f966e2bcc5868ae11002331444b808f13522fdc6468aa1019d082e56680a714d6017c586804b15e62a1ca558b3100c6082c58c926b1d9a094440081031cfa1acc2bd4251950e2c345988acd163249ac31d811d0c121dac7f48b42841752ac031805f1662013456680a714d6012c5868a87234e1ab43cc825111d6200c10588550e4625746d28ad084a352ac0318b312152040a08ecb0d150e2b3438b8d4e814f28ac053411796b22dc2053cae10096029c54f80a900be2c345798a87023a2b341ae82511662018c2b5810304ae045c58c975713562bfc07a8ab7295e09ac313862b055227945f98f412ec62374479805b006e4a044ad8959142e25d46a7920d21fd0aa65438acd06ba2c344ab8973131e284c5788d8b1a9e43fc0e984b919d509ae69189a9135e2fcc5ae899313ae4a046c585b31a81095e5868b31020620045708b37112e22e40478bfb17ed0946025805f161a0846550808a823b02a4025805f161a03a44569381011503a64008ae115e62c3459880630ad603a459b8897011e2fdc35681030e4648944eb8d411d9a03d402983108207040c57040a78096017c5868a2b15c2029c08e8b310422040a08ec8ad023908464008ae115e62c3459880630ad61acc0748b37112e023c5fb8723244a275c6a08ecd01ea497a047c08f1d1103a6aab80e9163226ac57f411d95e62c34a558f75166e33144d48c8d2702033e59180512ef9029e5158ae10152012c02f8b0d014e2cc4067810399a22c8a067c05f161a02a45158acd014e2cc42b58063009620041c28a87019e2cdc08b81031a6e04743b59507095a2d0a08ecb1915c2370cbb28a12822f1c8c5024103815228ac56680a700c62a1c02f8b0d00962bcc1c280cf166e1acc598856b15c22c64bab89ab1a462bfc4d78a171a9e43fc3b587bd2d39033e5868b310ad62b34570887f0c5222e45d38b192eae1dfc72390aa814f012c02f8b0d0e12022ea558b370fd22b845798b2300a22bfc8a38039136d013e2458f948097013c02587e115c1012e027805f0096022c0538d4d2c2a1cb445c40a780be013c025808b166e164c2f08019161a2a1c1cb8f23251e22b459180511662018c57f921d265601942278a9f0b7e2adc05382f11352040c49040a78b262cdc44b83970bc24a3c028921d014e3c8c45680630d5a20f42cd8bd90916512c0678e410dd205d4a4280270a023fea081c6a50d4647dc4d489af135a2f244b48a17148a060430793ab21be3ba44cc84f52749029e18081c127720c8c5ec83cb135a291448e408b9632164c02f804b112e2cdc027808b1646014434c8aff243a4cac5bf89ad0722291444583cb22b9022e2c9805f0096225cbab9593009e0c24874921d26561f645fb404b8b26017c58694ab00c6012c12b8d368097013ca848acd150e20f402f8593128e2a7c1ae8b0d29562cc42b580630bc20064045804b0e462c8c02881d7243a013408e8d8315a1022e02f94ab00c6164cbab808b0b36095c90e408ba9562cc402f8b0d009e2c6441e85e1135e2fcc4c989d71b163504259863b0b99013e02f8b0d150e29ac0538ae1009e022ca5580e911462cc40318aff1a6e3c042b58b192eae2dfc5fa8f308117040c02780a715c2017c045921d2656045c1c5883d254222b46d08b191646313434c8ab707be457208bc0a701164cac90e8aff009e0e2c0818a9f00be225c5708b0d14d620f40318fbd17ee1ab4245942729e22adc17881170e46172477a81a10f3642545df91712b1d045e03186ad150e2cc454f83630026017c5868b2300ca075c3748117035612cc1088c45127e01d44ee933b2c25040e053805f112e2cdc0278ae1161a20f41bf825109165d5c24d84971eea2cc403186ad05fa022ca138aff243a4cac21f810310de4a3cac4863b1e1e4a9c55991cb0b9a05fca8791e909923fec0198f55177e496c154846084a3013c1bf80a700be225c5708b0d107a022c57f921d1f7a166c7ba88ad1b4226bc58c8b23254e2e1482b408b80a243a45508062809f029c570805f161a29ac41e85af150e2b3402794ab166e225c135832d09762c64bab8251011512ee02f94ab112e2a1c58680130e5a0944480828100ea1c241bc82fd235a472a135c0a700be2a1c02794ab112e2cdc5358acd06d22c340b08ae1002620f454f8aa11646014457f921d26565a8c5858c7d05fe015c1358c7f16561a8425d848d092e155c60a9109220e0bcc1eb8b608aaf275c4f8925309b233ea25dc6a10026166c80f89a913662fcc1798bc91212275c67d8983287e5dc2135cae116325d5c66c869904d5013e5358acd06d22c340b08ae1002620f459880630ad60e8c0278b192eae49ac798898f132e26444f28bf3121225044688a151e823d8c14080b905a234ac6459395084600dc15081af0a8a12421d1c2cb161a2cdc44b86f3119e2c8c3bf8b190e464672045c36902c2004c480893912e6263c4eb8f63050202e4a1f84e31e6219cc01b808b0a82))) (q (q (ReplayFast.packedGroup 6 0x220c6ab86770c761504095810911b22374462899911ca246c0b1801301622a1c2d08ae1094a129c1358aff038e1b943928b2303b212dc2c688bd09ea180c06e83da84d71ab413596de85172cc416188b3018e2cdc92681bf09162cd44258a2f182a0a2c57088971102222a145cb37018e49345868b31166a212c5178c1506222c6416188b3037e1b6c51a89930ad6122c27386ad0ed61294145801320d22a1a145c2c314d61ab41c491991c160fcc84741bf961a2cd44258a35132615ac58c86ad166e1e1c3c2876b037e170444b86290c5e237437185ab130e499c7288a87002653120dfcb0d166a212c51b89dd146a264c4668a2f182a15ac58c86ad166e10b46ab8677029e04ac0df888b0796042446e88c5130e246c0b182c115c21b8c37481ab05162a1c0098ebb09ca15045a242c19632164c72886e30dd2004c543828b845a229a0dfc63b0d5a2cdc744932b27465b7c14581bf28d9031e59b8b35161a031c57f82bd919238c2063cb19018e0af41bc8b37166a2cc458695790ad635ec6ab86ad109609fc3718a35146e04b49338a1713ba1bb45438349243619dc160812b24e10af6029957884ff212c5f587f8818f2c6444b83790b8216942d58b37161a18b4317862911660b0c2168b35166215ac4258a2f146a305450b89931a120d2414d87bd074609fc01282bd297622241e582711c72237410189871ca2004c53580c7018641f215ec3472d3509fe5988b35166e2c642d2884b146a285c684856b0b5618b43178629057a0d1ca83827e857b0af459a884b146a264c5178c1516322cdc1cb94bb24ce222454383cb04e223744c38e51002629ac06380c308d50e5e3718eb70f6d0de645982c3166a2cc4586848b06f2170444b86db094a129c2b5884b146a285c4c9834909c20e5c1d1c6ab0d5a1b4a1cbc54309661ef459b884b146a285c684829b145a32345ae8a2f182a18b4317842d04fe52ec36988890e321c5413881cd1086210471c88d9153e2bcc1b288e50b62436a13fcb37109628d450b8d09057a28dc4ee8a2f182a0d1cb6f8763224a066413f8b13004e45ccaf2860d0c7631d40a791b9024252d470c437989162cdc59a954f148a221c4138379072336245704379966e2cc459a82c32a9e291444394830d5a2c347188aff00a622441e58e89142a12942538b6f26ca38bc20c8d57069200cc31d87bd2d0e4e8a161c379166e2cd45988b0d109628dc4ee82c316320e5c3b5924d0d5a0e8cb6f86e915fe17042458d57162a0e447668a6b077f504c57043a38d5a2cdc3c3876f0f0a1dac586884b146e277451a8993119a285c2b58acd0356071c543836b0596108c729820f0f7a0a8c53581cd077e0e8c44b8d570cee3f64095854524e10efe59b87870ede1e14586884b146e277457f85c11aae3f64320863f24e10e8e03786ad0ec214242d594131fbe122c36d8af309c21c6425e8b22872f0b0c58c8b35161a0de4598884b146a285c6a78a2f182a2cdc7188aff24ce2b349118ab705fe071c1cb838d25323a748e186af2db10e5e1618b19166a2c341bc8b31109628d450b8d4f038e28bc60a8b371c622bfc9338d09057a28dc4ee8a2d16ba2b3400b8a6b046e08f40b08b15039a0dd4220862f0c5a2a7c90d9185026604d491b42c3966a2c341bc8b31109628dc4ee8a35142e28bc60a856b166e2b3435f92690efe4dec57f8d090692353c8378ab705860b241cb975709320e8c4129437290606ac5668b0d05fe4a6c5358161162a1104317863b27ba0614a8143a3961a2cd41bc8b31109628bc60a8b370d7e2b342b58a35142e1dfc1a4906f1a120b0c16483972eae12642458a3713ba241c44492290862044421988d9088258cc2d58f6926be015409980b314d50e5e3bf884b146a264c51789e519e613843628e3f0d9a150c34f87cf036624bc507437991762cd41cb86bf109628bc4f283792eae469ca754379966a2cc445d8379072e212c51b89dd146a285c51789e50d7e2adc93d91a715fe3b7c59594eb0eda484c24c8d4f03560e8c535929b28260bbc97b973287472b345988b0d1a120b240b08b150882186c3208f6911b10e5e6638b188723185479e438b8c822ad21c2c69f06ff0bdc490437991762db21abc8c511ba2434003847121cd0c4699585c12aa50c2642195fd06ae0d4a154c109021a02e2135c1bb038a009caf2860c84171f543b1824f28b103de99580f5296902f65328ac715322a94576405f80be49a2053cae115e626dc4eb8d4b1e6e4b5c8c4867300ea020c533814f17b20332047ca6b15e62a7c5668b0d1d9a4bdc51292b9009a2cda02fd6371489012e02f8a870096029c535808f071602f458c820b16461a6428b883f01ee26345e48d07039a2f3c92d9123083a028c57140f7950e017c02580a7011e02f4535820b1646145c17e8b0d071609acbad832d16321a6457984bd00263a5427284e31662157424594ab115a0efc59b8c3301ee1c9c7aa841d1cb64c4c01384fd0a6509ae58c8b230d322bcc57088012eae033c1a089b684170e2c36580e9023b0e2c36580630d662cc441d8b1915e6460459b877f1f1a2eaca7891990a16289c3a18de4817b0e2c53580bd02d21aac391928f00c604742f640bd9646145c41f8f75270e018a047c0a714d6017c586804b15e62a1c566816104162cdc047826b1646) (ReplayFast.packedGroup 6 0x1342d340e980de01ce0258733009a45543df8d75011d01a6025804d0b4e01a4b00850300e2009c1c7843280d301342d3804b00d220cc03895df1b664e8c981945880d3012cbc9804d81d2012c034872b107601cc2f380170bb20e3c843974700c622e4b8486b3009a59145d58163011d03a602580690e5601cc2ec837900c61acc6b9811c80d301cc2f38017009601a41ca80e9115a0b946018d33056e3c9a074c069085a01cc2c98caf164612f42f3801714d62c3402582031662018c2b59181166e03a454f96c716321dfc7c680f50c763b0485189b7137618b431789e5142e42cc61b40f5a43218248cc850307f103a6034807300c6460459b8b3100960e542c98caf107e0bf41fc80e916321dfc7c689bd1d0e140c746951324b24d5484d40e98e6241ea067c0e9161901a658680730bce29ac56681611646164c65785d900d252ac06780e995fe3b348a38d690881033e03980692956018c8d3886110ae01342f380170b2632bc58696211d1a033c17e8e872a2625bc2d588932135033e59194ab00c60134b108b190d322adc025838f159a29ac54f8fbf12aa2a940d5805512ae16ac4f28e2480d32c3403985e714d62b340b08b230b2632bc0258b371ada2bfc0348b3100c622e40678a9f13f2303455b89d92bbe4e8c31d8440819f20fc17e8a531f6e3a1c41c95132b4216aa034c073161a164c65785e714d62b340b08b23166e35b457f804b071e005c39980cf107e0bf40b48fef00d226f474388392a2647e42d5948923d901a60398b1900960e3c2c98caf161a01a459540cf80961ccc03985e7002e0e3cb6d8b0d0b2632bc5358acd02c22c8c6b68aff0bb22a7c4d389f9156e4e8c6d98e8f187101ce03980cf0152178407440cf80e6571c2f6883d002e012c039839515c203dc44b80cf0e62386c82980632b864b1c1108344819f2cdc586804b1632414ca268b3080e72b84586804b159a01cc1c789d913ae26b460a80cf0bda079459b80f7112e24f44458ab707960bfc07a90ed15fe48745d241e595c2012c4c094ab2eae2cc40f28d3705d601420f2d4ab16622b840f2859b00a24872067c07313b226e44d6804b071e2b8458680a90bc22bcc1088569019e095c69b94231b82464cbab4073961a01cc2bd8a6b062217b22bdc2fd009602a42f0821100c62cc4bb3810280e72c3403980a90bc22bcc2b48aff1a6e431c1088b308ad3012c02880f510762a8439580630d6646845d58163a332142c7d68b4c80e72b84586804b14d6005c2f6816300a201cc5508b3105d62c520b1c04b071e2b845868aff243a34dc58a94ab0e662a8407b8b23258e2c645bf8699135a4574522816286232b84586804b1ef60bf4591805115fe487469b8b15295615a41e58311148a26b45bf8b932d422c622b4c04b071e55148768b188ac718445c7850b16dd03a658680e906f2022a2abc6670c69146e35696de8a2f2b6c3bf8ad48a2319e470144c78c3e2b5225dc7331ba912b6aae8c1889271acc9e044758d6648d2239c47308e9113e17e92a9223a3e1a21fc04b166a2a1c1ad836b08d62b32219c73314561442218c38f0095108e0e182fd064e0e0e743951282d30e0c0b4907b00a10e8e1e88ce6872f2ba457943798e02012a1a4c0631b590d1e54f8365150d0b060798b8885371ca4096428b8ac618fc33841a185fa429a0a9c8c713a6193200ecb3101620b0c586801d0ad6054a0aec8411bb1054e07f8b351662212c51789e50d8e06ac35f81530c3618ac57f8ae110fe0fd41358f9d0cbd054e4258a35142e1fc413f829b003628bc4f286c7035628dc4ee8bf3085a19dc338815d02a6486c535802b16a2254416681af07ea0e24195806f17b23d7c570401d96622cd44258a2f13ca1b1c0d586c5146e27745168b5d146a285c161842d161a068400e85130a42124c28d85692df619dc13f921b02560a6c7d588e90056254416681af06de0814003949f153e0bd403b833a83432cc459a884b145e279436386c501620b0c58681a1091e06ac1fa826b153e212c5168b5d146a285c145835b070e0e245438a6b22be0bd403b833b040a4882145c1ab07ea09ac54f842d065601540378a6b0ad642cc8af8077188509ae17e948c83432cd44258a2f13ca3f9436240b1858610b459a8b31161a2cdc058877f28d628bc4f28bf3182a0684570889719462c1c7bb8dbd10ee3e4c13a96630b39068659b8b3101621dfc161946b146a285c59a8349161a342414d8a2f182a28dc483899313ca1afc216826b0516209434b86990d3648a44448b23165618bc3168271108238e4746806704061cf40d0428b8b5e0a6c598856b166e1dfc21694370d8a340c137848b091e4d7c535828b156e3ffc8008e3913120dbc1068fb309ca1bb42a184c6851706ac1ef82ff18f20ca41ad838706e601545438a9f041a310c05c807702ba457a135cb37166202c43bf946b145e27941358d530d8909ae5868b37166202c43bf946b145e30547188aff0d7e1a5c34c869b16462cac5139632840f06ac57988291d120f7c17f8c7906520d6c1c3837300aa2a1c54f830300fe081a0dfc6f51645058e1e58310818f105cae885032cf502c659a8b0d1662212c51a89930ad60b0c45980c7166e49340df848b09ce138451b89dd13ea28bc4be8bf316321ab43c3876f0f0a1dac216828b110a)) (q (ReplayFast.packedGroup 6 0xecc1de8b8e80d3142403193030c264e8c06394fa80cb018c025887f04ba01945da806900664dc4ae780b0811706e494a4069883251c2032c7510a1255a4762405f90fe3a24a41932b011601a4a838b6f00ca017a034c87f1d12520c034808b2656023c41280a700962cd40298b19019e389c20b95cf0065033e12e86bb0ed62dacae7924b24de3df2053c04b166a21fc995948300a63a24034808b1cb6023c41280a726fe0f8428185311746573c1da83b9076e53ec019884b1d0e1ae450c8a351ac645b425989f50f7a06fa053c87f2656520c0298e8900d2022c72d80a705fe033a06bca2f13ca5d5c36240cf818e4e8c96f825b082e0f02063c50b2cbe4fa49818608814f2dbca7d83c705062e8a045c08b2655023e32984191c3d01a60348ae110fe596499594831d12209c412842d00962cd458680b1112e023c06780a680cb140c032937f004e031c1608e7528d9033e30589d12a0e017c0198b6f0a061064b3d40a7aeae3622047c04b166a1dac0298e5b163203fc68a8d89160e127413a83da811703b41f1856280d3012c59a884b1d1221fc995948300d22a1c031805316321dac4128a2f13ca1b1c0d58073870e31e2034c04b166a21fc99594831d12018c0298b190ed6209425483df05fe29ac1b788531a2a28bc5168a37035627945ae890706521b1410380710916396c9cd80b080c7018c02f80658d721aeca7d88370ebe140c9bf83c680c7018c063805f0a0614249bf82c10065018e5b7830b0a161d12028ca9f06ce035a026c04d0c4a188c470404d9116221c1ec878911c1012e026804b00d20144398807301160e3c45588af0d06018c356910f1a6201945f891391c45022e028804b0862443c70d40739fb60132028c04b071e012c028872b011601340478073014e2cc2047c8a110d501ce59b806901ee2c643bf8073002e29ac026804b00a21fa40318475153e022cb84872b19da43dc2ee8acd27962bcc1af81cd0902290c55b407380960144656804c80a3022c026805115e617740478b3100e610c4436408f811e0132028c08b009a012c02880a791563782028cb2300d22b840288aff16322cc40318073014d022e0348b1915c2012c41e883b15e62c8c0288aff01161ccc42a8b3100c6029e05391a7166d029e30f877f25b1022e58c883b164601a4028883d10022bcc41f8a9f08622b84026804b0116368c22593a11661022e34c84bd14d6005c03f874f211a2c844db407380d20144570804d11424e82034c04d0096029c031808b01d201a44198855019e01cc3724069809a178c0258bf1009a03a44578acd11422cdc03480a700c6069c598804b0e621cac58c86ff16461a645798103148a03d44f3907914d630dc177806f03564a62081c0a716621dfc031804b11124dec1e58ab7292a0bfc743951323f103d6053804d00961cc437f8af300d22cc40748b1925ee1cac5918699115e2b345228a3f181a094454f40e9809a178c02580e9071e21b2074c04d0bc6012c21888710e62033e58c80a7166220f4579804d00c6022c2f196cd166e1dfc21285a4814f01342f1808f809622ac25d408b80d201340d3808f009601a404586bf009a1bfc57992f716461a643b585e3014e2a7c62782fd11422cdc12880ce81af557c53540cf93c628fc363888903560f2c83140a781161a6425e86bf0ed601342f1804b014e0bc455b81f32bbe4d8c3dd40a7a0262494245894b0e9e2d04535408f809a178c676804a81172c64045806311d64252045c04b0e62023c0264069809a012c0348b190e62022c8248063011f10c49b6408b8096013403985e30a3635fc5e6806280e706ec0e28afa80d3013495a85e300961afc5088fe92b9e58047d694d300662bcc170876b00bf43143a2404d80960134676807300d2018c026804b00be2c6439880650d5a3c4202fc05f164601cc0348063009a012c10186bf0d32022c8c0808f0b4a3fa430486112c023a440768bb5022e53ea047caf3097a2cc4586856b159a2bfc97b8ecd019e451c6cc815902c226ec3e387c511ad022e0348b31166e1dfc591869900be2bcc039804d161a169424586c513d626546c6405f964601cc034806316620134586804b16aa42c43988b3716321dfc34c805f0b4a33546a487bd2015017e0348b31161a012c0398b550ad61cc458c869921622cdc3bf883d00c61cfc026820315fe1704995926900be069466d936f147e1f1c3e28499091e275c50989691a12022c2168b0925ea4192045c26f21660b344a6899911ca13d406b86410c0101ce0348b31009a2c34025820315c24f6457f8d3700e648741cc808b1646023c41e8e171632029c5fc9757159a15ac5bf8cd71e9e2dda053c0691662022c026804b00e6023c41e8e1727b24eca047c08f0117012c0398399009a43ba039ca6b011620ec039408b94d6022c047cb0d00d2040c598408b907a01ce5868ae100d22cc4026804b19da0e3c36780512eae487469b93a10b362fe45f989d7162901a6026804b22aa1ccc03493d900e65e4c6ba883d011d01ce034804d00961ccc9ec921d15fe52ac44b838f15c245545668b370fd22c340548d752c2a2a7c7668073007224f40534073948a26b4054804d009601a41c794ab166e2c34662928f011501a602691df00d2012c02691550e6633b41c78d75134e01ca034c06901d2) (ReplayFast.packedGroup 6 0x31e025808b0d5a2c64359812d0d760194029950710fe0e4c0638ae10d2e012c59a8d1d03565b64a0d40c9aeae0d02063c04b2c9e16ac2d38fe92a2212ac2f285db1f5a14b405891152635029e025946a81170194029950700c6012c59a887f0116029c0e196d10a062efc047802722e2579430681210c76053c0bc8b0d112e28c433940a780a6022c8928065070e541c43f804b014e02c407b80332ba2140c5df832b05aa45c401340a780a6022c8928065070e541c025829b05ca023411a80a707e20b5481d829101d20802053c05300ca022c1c3950700c64c9c2818bbf011e031c195408b80ca0e1c029950710fe012c0dc808b05360b9411a819f0ece140c5df808f2cda06dc063408b8372541c8cc804b0162022cae780a68117541c8cc808b07e23b52053d56d2b750196029950700c621fc0258b35150e019459880b101ea04b405381150ec21d8c281850902063ce40cc80c919ee527c0678b1882072efc0814115aa0e4664025887f01622cc459a86970d5a1aecae78b1901ee00cc08a95af22e2140c0138bbf05aa04760d59436822b288ca8d835b019f3ecc6d740a781ea2c8c0258b3500c62a1c3de80a70d2e1ab435d875b185256bca8d8a9e814f03d40328053009621fc05895cf0fca0ab415995072332490c2818bbf019e0a4475980a6819f012c0328b3101ea014c43f80b11f32573c9218503177e1f9415682b30572492c0968b232a0e06ac08a811d1632033c053411d835603d4032804b166a2cc45918699286d04565df804b166a046ca6d8b19004e1a643bf8179134a0d6c68940f580a6541c0258065233221fc05886b31cda03d43ee8033022a3b5407b81bd03521c4441c41178fe64644b874115809621fc03280b100a639b407a87dd0066194c3ae860881eb014c73686b30096019443f80b12a0e1d843b18503177e03d4081c0f70066093c05340f7ab8a542a07acf391daa4e32074d19906e63d54604832b06a2067ca8e40c98ec2140c5df87632a0e1b940678199014f009c8b895e5255d019603286b300a61f443b085030ec639b4a83806300962cd48cc8bbf019200841718f39049e00ccae2930f2b4e18ec0a4813f28b654c405384612db20dcc65440c980ca1acc02987d10ec2140c3b1950700c651647ac80c9018e1f4435994590ec2140c5df9507233239b407496692bca0c94090860d2a620e241b981791cca4d3c8b740c9977e466402594990e8601c441c80c90b4e03a442086a90be10196029806300962c8c096806501ee040c28195af01e9040ea839199150e012c59a8027177e43040388ffd285629ac54f81ab2c4903de03280532a0e012c0319199025a031c07a85030a12009c5df80e9006659a49b882dd2bca0c9440d845d024103d6a8391991f5a59a49b893270eca1ab412f82a7251a288c40d8453285503a60138bbf01ce05ac09040c780962cd44258a2f17e6014c031887f00aa541cad785030a12009c38e91710c1a59a401680e880cb012c59a8063164604b4029950710fe099c01282e3177e031ca6d8ae1109628bc51b8bf313ba033c03280552b5e0124284860d0c7603a43ea881b103a22c42ae8b0d112e19c2074cae10066516c3298af3112e345a032c0532a0e018c55b8b190d32012c59a8a87109628bc02f942b2a3606ac54f920b05e242fc03240cf8d5a5d42063c0252a0e2efca6d95130b560094a1581c90955031617e91d8814f1acc3e8876304163ce4b2f8bbf22ea544ca15406580962cd4178836503ae55640328ce717da37bc206840f0f120f542a188e6811f46641fc40698712349a029c0691cb60fcc0298b1900962cd43cb876b00c62adc39f85f500be21fc04780a70a1203140198ed5112e3372062c04b166a212c16e829315c20fcc07f805f10fe28bc51689e5182a25945ae8f77110e22241c28631112e0f4c47088c5116205e4b328949121a3414233843f04922a7c20082f12e9a0ce2053c06300d2396c1f9808f00962cd43b5805f10fe18447d68609022a18ec4258a2f182a221c44b88b12b9e534c01982dd25d634141c48ca8811f014c58c804b166a1e5c72d876b10fe1d0c038848b109628bc4f286c51c7e1b3434b8b2303561f44194942b106a4654285847d18261c7a034c053009621fc0588069011e573c308860d1746140c28587590eaa18ec329864f051a466401980a7265a20e4a8992dd108d029e8cc828d00962cd465483892381023e0318ab700d22a7c178804b166a014c43f80b100be573c04787bb1daa008c28186090a62539c01992d329a618ec1498af324b22b84654884b2bb60e240bd8b2302de5b2a047c06300d2012c59a887f01620084146828307e2023c1ad8387071221345358a2d16ba029c06292a5285503160a292192855029e5438ab7153e0bc4ad794e70626142c3aa802d107257140d481cd03fe2104181408f85120fc49a594e702e607e2034c04b10fe02c403182fd06e6573c034808f051a0fc4191408f86e60bf402987bb1daa008c92094e700664b4c1368a2280d30dcc02995cf0c2218345d18f550a060fc41448e2d2ce5018e17f806280cb012c6ae8b3480c7018c03286b90d761d54a7e406580c61dac02f804b166a019412d841707820f2c062406580c621fc025806500d259eca81879525be02c2034c065083200cc28480690ed2)))) (q (q (q (ReplayFast.packedGroup 6 0x48b48ad8f4d013e4f849f642cd84e60b32411c2ff18fd20461ef82ff06520c941c381ca8fff1df413a8e6a8ff318b43bd8d5c8fef1df41e98e6a8feb04d447247e585fa0dcc42280f91812118404f817e8fc30dcc17e83508de7211437947d982aa01ec05947d591d21efe17c80068f6f04cc4774131826204d479b47a7a38a129c3d0c6e9064216aa0d6c8e5226606b20b5c329064a071caa3410384b609540b5803309fa4c74081467f8a5e19fa3bac2e5070e118a3b9c78911b51d7eb5f90d48eb756740b3474f909e28dc48382a926b904ee1b982fd1eaa11840bf813b005a481c1a78843032d028e17e83f90d0a179445890310d1605cc3a784430eaa4a0c0f3884501460d3a3aacc212a291d3e17e83f905ca118c7aa936329ad17960bd85e52062357c5df966500311d1600c8d3e8e873874a3c4741a02a33c239bc2e51a4d1cce03d88e48e63102c5a8472da4e60bcc19b472b945a323451a8a171ece486c6fb90708e4f021419c813520511c8e2cf95dd00b51c76185881484430e1c11047178fa22072388c1150b464064374413d85ca118c60391d5027a2eba384c0af03591c1e7b387c316a11776a1f85dc8e03466403341df8d32316c9a881de8dff123c36246f38d6653c21bec37d2e911b9e0ee8409066d1b9651c88d1145a2d74205959d086d1b6e3f68c73025310d4094843c8d9f452c1e246cb8ae615d44589675177e301c09e817918aa5c7a351c3d91f891a4e3c2918a8d0f059421e46118f0e4a4c444447f86de3cd213ec17b06ee0f7c20a8465116209f2110ce21038e41a480193530dce1dac29891992a9212947cf847f2d7e005c42e823d0c22027417294b5244e088459b8a9f26ae29ac59a83671ab919b61dc941a8acb15943368c5f086d1a161b985750ae63d549844683a41e43e4bae4681839a423233ccdf12e8919a635b86b52db25cba32fc0370671186e3b192ed103d07fe01985730caa1a4a0fec1fd03fe307415b8ec48c1f23cc474460ba01e14b4810431383ce0c4a2f6c6d5107117a6b5091ca83f70abcb9b4197832e07ea2f3cb3f10990c06180922a8bbb2394188445f802627a476c8280865f3f544f8832f18b510c64c1908484530ccc428420ba6161fac67241438f56460476e916107ea17742f3879916b21e7c3d0807129ea082c0fc8b910712504c0ba8431011e514c2d580cb08fe08a4432952b02864ec407e420b80e21cd43b58017041616ac36a84ab08fa11fc006870d0b4e0e1c1fc85f129c617a422f823b182608022f4c1212662413475595610ba9082e038832b0b560d6c245820a8bcf0fd444d45e387125a7a2f0d627166917768b091810f5651d417f8edd0f322d643cf8ec300e20fe4224910b251a47422edc4c91c2502761fa809d113517662d2848b1aa1174e1008eaf0faa1d8a2e4c3d724ca39aa0d3c6bb034d0ba6a5985730aea0ba401945c19a0223622dfc4830992490a2dec2ff21ad077e474893503bd0ab641788291792323415645b38d565dcc37242998d0a1a1c14c45a9a126129c1fc457b9eb21d94383911a8ad302dc472810710210da681394a2850305841b48281279e02e2183ce8d0705084618382108ac73d34a8791ca8abb1ab4705451b86021adc41c44bb8372553224fc2fd2699124e1c6941089031acc3ed876888eb00c401694fe88d701bc1c681c72231119e7898e6f2f3615da19fc075067d0ece25383b285130a24636445d80421e9c1428bb888a71cbc1ba907a88975ddca4f44418aea14ca21fc0712032586c0134433993a2ebc972803286f30de454f443180da0482212c43b04e20f721f1c6bb0ecd0ef68cc8bc287731abc35896d8876f210cb9043b38f4a1baa1ccc14302320ed49204395837201ca1c9c1110c690e3e5738a9306f301fc6214345966a2c645f68b22862709743ff43118efa1dec46c43038c0a18042c6861b11b90bae0e0904e85c3057c0ac8f6c858320b45168b5d06ca0ccc24f8efc855b54cc2dc429b84a6009a141c321063a08f212bc49b178e1b1413b93dc84a301fc1b1833c849f0f7c50f42359d46221a108c35521a20d4200ecb2316321a6400e420b966a214c51789e5164638fc58c4207a332081a0cec19d2db21abc0e54207adb20c920fcc3f51f3a3e6c9a341f3a39e0a9c23041e58b02185469e41c588d60a2483e40e3ab4a038c09041bf8caa33c20dec84507022b3a05fc1c7070e0b9439791c3047a08d40dd94452bee41cc00b80bf18ed06ee1c3872f038e0b9411e91c307e62ee4357941b2db2005a0dbc6af1b49069e5b5825d2d0506961798dc6833f165c21382b91d8d05be17e81ef27ae0dd49e892c11c1e0c920b5c25d04aa03bc0728501004d05a6016802f01d62cb20b1c6e708fa2eda09fc6311da104b603f833b067a20bc09a89b4822b16ac25384a5210650aa081c00f004d03de30f8d2281eb071c04540e98fae3ea2067c30526e9022e17e83f5291901963c8849280c73d743cc86e32da214a4228405f8d664f8438f405380962cd4031805300ca022c41b86ad0d762c6402f8ca12a0e27941fc95130a06575c063c5ab091641fa02fc0c700962cd404586ad16321acc0968b230d2e01941018063156e017c570884b145e28b44f28c152c460e1c067877f16620b9400b8e291a39033e4448bc51eee0f541e9838527b9) (ReplayFast.packedGroup 6 0x18ac7e549918d6a0eb4a87815c931b051407d498b8b5a566c32e49899e5a374caf68e04930f0c141f5934c930325f44b28fb101b25bba4bcc0572141181630f83a2860718f434d8587109628bc51690d912fa32341c282f91f623f3427583028353098c0d4458fa65e17521d6c6b70d6a0bf41bb9055274e066219bc8792e65054619b81db21f2163a06dc40701b621e41d683ab086a10dc1348245105e0be40a8812b09d618124bbc6a1052e50ea4bac6a10f922f9a4b9c3d711b525be425861f169d25a63508f029167511caac42c1810a0b02453c581213e441a1aecb3d114e0d7445941998d5606624aec8430d6e07d495e42b5a5520ad407c495b84b603aa2dfc82b0b7d21d61638b4488470dd4211404d90ea0132021c82f008504f6394813c855b20b4156435f899a0d7a4acc4bd1ea104de0aa8136834f197c0d3430f906a0c3a1dbd6b1076d0c4e35783129233210448c49578caa4b32330c02123d517d62fa8660801317d4004400b8bea002a07ec5f501f914362fa850c81f717d407d4955a9f62bfa445d5e515fd14162828afe8c0f181c57f40e781ce2bfa076c0ed15fd03ce0798afe89ff13fc57f465b8cb62bfa329c65315fd19463288afe8c9f193c57f45098a122bfa32cc65915fd13ee27d8afe8a17142c57f45038a062bfa439c87f00a6222a414c87f00a6359a304c6b5108200342668f4a8b7f20b430440298c3e00a2093c875024d010e4148042827b0e1c09e45b3801a16ca1afc6b90b7d08a61b282288007187c001416ba33205aa16cc35f05b11ffe43987fe8ff321cc3fc47f790e61fda051c387014504de324813680bf210c02f45118a96144243dc87b25d1251e2c2908a8afb35bc2be494180a6328a449d473112524fe8c18b1a927729b44534877a982218a1d1c877074524e642091ae926f1cbc733492f86de32c23ecc35f0fb1158e42285628867210c219444f86ee113a0b4ca1f02d10ede1db8f6a924b0e1cb30441ba972218a1dcc41b19910c4e8cc83b886170c2c18945e5871217922edc6b90bb5248e3558aac80c71ab403149198d6a4fb2127c2ff049d03ae18280ea92130dcc90342d38d560b4a482c3751fdd240e41b8e9892030dd480148ff8a5245da47ec387246523ee30a8b7e91c71acc8d044838d6645b21c0c3810905040e12e810282371ac408d475790821d5a455c6ab2e9d184e9cc88aa8907025c42281ef274e0d3c41b8f4d099a4fb498185d48573184c57f42b1812e33c45a3901503d64ffc47182b1057220dc7a684830ed123ae2ea854909a5238e422809707020d5246bc837108a1adc0fb86b511a504960c6812491a7543c1ac416b804e45c45e0952d0395012e025816a868b012c1a248cf809657622f0c04b0bc10b0e02582c28163012c058415d8096057200ec04b0039232e0259304811b012c04648c780965bda45dc04b2c65135602584d49173012c9bc48b7809628ca2f5c04b0bd50e6e025839a916b012c45a48b380962a0a457c04b159122b602588ba9157012c59348a780962a6a451c04b1165228602588b69127012c59945f1809617c22f7c04b0bdd17ce02585f2908f012c423473b80961cea39ac04b0e691cf6025873c8e73012c39c48918b4a122c71f488d8372572a242c6b3090904be20d8c08808717f4301812f0085220e2619085172a102419e475389ba4d42306c4c30c1a2d7a38ac1db1c5637bc2a187cc8cf319e438a4669a44638c4554458f92fe25c45be858f117a42da306d3510f99182634e869f2e610cbe34c8587267e12f44bf832e8853012c5288a9b2eaa2b22029c05329750f26245926c834f1d8c0818760823b46fc3e64053a65652d402980f3034e2dbca7d825d0d7604743b48e070cbe4b842848bd127ee10a208ec04b296a014c079937116622cdc0d38b6f29f60f2458c80b110c61aec41295cf0066047475943c981e603b4a7286bb2cb6449401380332b063aca0d3c50b0c12012c43194b500a619a458c850b0d7203b4a838e5b01624b7c12d916d0ed22c8c3de884b0ed6142c35c8825146a1d4c4fa80270dea14c47e04053986a52d45b78053171d03c624d8d8880a703c4a5a8b3700a647141f48503034e53f2078d4b516de03c43ae83c926061832078c613296a03c4a7e488186da29aa3a9c825145e28d44f289f50d8a122cbc0466981e603b428586b929ca47acae880271eb600ca30bc59b0b3a01648504601809622d43054383879606ac13543039dd20c0a18cc31907050c0e18186170c010286abf80a128b9066641b866882ff0664b9440c3818605fa2acc753157515362ac854d0d191c7635d871c90e30c147438fb52a1d21be8e28ca4876b0ed4a98486d860a429a435ce57004d21a680c811490c7012c59a45539c5e1d9c3b18b2d0aa603aa430c7c32c7d217617e835524f2472a42dcf4324e104562d58115094e1b842284859a406237242bc7910d5a1d8c3b092f32849197e35d9286807700ec32f45e991964b42176d0190db20bb2201c4a705290ee635886ab10660ee482a83770bd1088e908822285c30bc42018a2f145a28e44b28b5d11a24a041d483ab086e10d4134803d05c10c5641b9199062a46920a9c53902a5215646e90a111e61c8a424c159026210da41fc6af19291bc637885b8907b210438a483b90821acc0f788fb1eaa)) (q (ReplayFast.packedGroup 6 0xda47cd889b234e1e4c456955f1f3a01c484b876b004203fc0118863047215342d385ab265a1a2433d86d51fd211f409085ad017a53c410c8846817b03542458853145a2d7451a8a17145e25f44f294af017a03f4016825f2c3a1ef458c8a9f0fe61fc4366872d27be09bc362820527ba209441585150a3a180a10cc2ff10de54a44678219045a156438c457d8a5a15f22f6c161125d0cde2c38b311656214c51a8a17145a2c646a8876d066e0e14395848f10c21f521b4c36905fa226444d8813108a17b43314813913622641b4849f102612ac57788ac90270da444d81150ed60bf443182392056214c51789e516562c6434d83490d8e210c0d58329101322fc41c47fb9086146a3d6c5051431126654f8a6b15e62adc552895f1472531a1b4c7ad06d22b344318239113640ac3b581152abe214c54f8b1914d62cc443b8b2b15e628b451b807f0932484c5ae8907250206ac55b910b00aa456405a87d902b6137c838827f0f82461205ec0bd156104564b381148f5b204c431889911361dac58c8b2b1736122c3d644ab8be2169a1b4c863047212ac2eb83690b4a122c6a8909700e24e12255c8631026226444d88ad0ed6198c3d488090ff6122c255875714c32c648bc8b229027226440988ac8f5b22ec331c5ab0b4a01c42eb86628f43430c2d5430785fa211418390968807420c3d684a708061e824c3c755004d153600691991f3a01c4194832503720e6a0bec503131504062eb85a50eaa3fa435d8e8d0ec221040808f9902fa1532440cfe90b5921a674390c30651205e36a88bf0b55204e3d18451022a21a444d8023004a0c8475a42ab85fa06e4155471180460bf425d85ab0942543c50195312a6e03ea213d37126c10a0e42282fd06420aac2139513090e14cc40988170505198e62388ac8473218c11c852991022b3211ccaf50472008c56782fd06b634640378987093e504c38881b90b5614a425090552a6204e4065821b069e54dc2cb80fb0cc616b2388c8630c272b341b58a868473557c57c83eb20562bd4431837d047206ac19081c714c216ac1b6848b0a5214c45608af72416184c34b96d084732bd4011802506b62b3c431837d002e2be481582fd225208e43d68711278d08e600b873515da08e40f5917c94c3218c8158a65159e0df457c81ab0642071c2d58a5f0916482c90986990c2606845304af9a0562bd40118863159e0bf41ad849f06463e740d5861306fa071c57b836d14ca484c52f4af7958e484c5604af590c62b3c17e835b2106127c192832300e2009c0e1837c95df01c46234aed802e1cd411e4ae391322e7c1f5898a8423079c1084adf89fe544a155c1e705564a0a213c84505fa168c25087551406079c155c3550466051c1558426959f218c457cacd06c22a7a1aec35d167e22ba565c6990f8a2f9a09ac135247d2b260fa8210957b056c8c24ab58b4e16ac33d85290b592ace52184a729412ab63208b508e6310243984aa99fd216aa368c5090b5915462b98eb1176a1b442a88690954f00347588bb500461432550c72f2e592a6e00680311eb60982144c07111561c946c284a7094a009ca8981e905111a5686085ef0d292a0e8cc93932a25245e41b86bb0d72245a53bd6d113160caa53ac5030ecd16a60e38f650b5129be94e832494db19742d681451b55069e0d38b568567478c3f182b30b79299e1ef8a1f22a62f4401980f31ac1294e0768a4b1d622552528d2631a75293e93187609497142c35c876094931adc6ca4a47906e1ae44aa83c69463287c28193270cba16b40a28a30948b14245e84a438d56360251fce2b2ee21bea51dd5d10066194c2d64a1f8d661f6c50f4a338ec2140c01342cd8ad60b3487e469f8d8a1b3434f827527b928c6019938d090528ae2c0884b0c2a3382513c50b0cb90cfe42084cf1ba255740e6833f0ba928964258beb1a15287e2848760943b1aac64e4a1b8a12286632885ac80db4f1c0369096942b140c2d64a1397a20f0a508d51313c2046c12593c6940b16042d649ff908a57f4660835293f7071c1ba932089a733c442285d7212e485c7b785cd2622134c2b9868c93f3195442285d7212e16947b78c6f2c7656f24f9c9551c09038e4e480e293e300cc5d78fa493df0ddcb73437f86fe4cf2219c6ab0e4210ca4f6c4d3039220fa4f5c4fb00650ade16e82b7103d279e39086a886c7004c1b1821293b703cc3298e0493b315cc328869093af03b48d1895493ab039c15c49d38c763812375c72f0dd509162458d78832b09140e88194935b0c9419481c7073516ce1bb91c3089d11d64208f4b1ce6027c484445d860a21146dd8d97135a31a44d293e5089b47a415c43c5a0661c844e483c526fe3cbc22e8419082e2ebc7948ea5277637ec226881888bb1c844e48b6f1e5e39344e48b6f0d560f0c0078802878b4dfc79787210d56105442184750b6605fc1e280ef001e2ebca7f80272e82152422e49d18d6237724e4c6af094a1b8a375c1c7190a0bb437549bf92aa54c24dec9550cb926ee19283232d7e26aa4dcc6ab2af926ce41f9512836f36a442281b70ac526c61b98ec30896129c2d585a520320d342f849ad92aa1abc41c40cf882a0f0406794cd08c638ccab749ab952a31a40bf4169805a05fc0b449a787d6474461796bf064a0ca41ba928c934b196c32c8032932f) (ReplayFast.packedGroup 6 0x4e600d93c310c5035e4318b2b1662035c1ce801b05fe04e443c828d159a2b84425861d145e28d44fe8a1713ea25ac5c686d316465c9435082cf294d0a3609c887907d6006c58c8ae1060e1a6c2c0835b22b9078607c89a682730bfc1f580d70036193c4b585ad1c0a14ac09c87b50dae0a34b5f83230bbe0c0a06bc86301ae006c595880116620d24579833710f225ac00d8ae110022bcc19b861d165633a44258a3911a228b46468b5d146a233450b8acd145e0bfc1f586670ed6307c43080ff13722ce454f872b10be025446f8b5111d2461448d88db126a09fc1dd882d0d4e230404185b90676137426c81e1128e08540b28518877728d450b8acd10c228dc86c83bb145a323459c8a9f0e56217c1fdc1a511d10eee24684f1096a244219bc01b109628d450b8ae116562b341f5896b02721dac3d78c1f2c5621840c294170602184c543805500d61cac64c833714d504e609c896a866f12344338c4281af035c4314307aeae354206bcb192492006c4258b1907d6226c3b580d68607319c1f5889b00360c0c060868d0a5e15e42a385ac86073e7cb4589f2859f1dac60f874b01fe41b2164d14715e50a8626084ed12210a0e202901c84e7153c2864269a02e2ed2131cfe9131508e6150834484371ae428087608353140c32e814d94a603cc9b8413981da307a08fc11f023204de2d58fe90cb904064c585ad0cf6169a07ec421029903ee7f491ed0ecd03663278feb0b5902f62ac85aa80573eac76b8e4f04e5006e56680bd2106218c00d941300de100c1fd83eb079608e401580d91a320ddc4278a2d1472323446880fd234e1e7c45680fb02021004586813700ea44bc57941379de22aa4b684101886e2bcc586814f228e44bc591807523a65b2a07ec23910c602f484184030036504c01580d9109e28b46468d1903560ddc17e851307d6040409b8401161a2bcc1b48587225e01d41a9834f1086073407e8c9f164504dea768a2f147227944688b19156e2bcc5958b0d06061a6cb264101803603641bb8d19005602f4a09806f08060ff41f585ab1fd215642d6813925a63a3c6f980cb069e086c00c40d9817a420c00d8863282600ac201851307f60fac1e58239295e03648d388ad01f6213c5178a2d147225945ae8c8d11a210d458c8a9f156e2bcc58682f10dca21f41d4858706d2260486c82690b7d03ee3cf85030b5a1974747814526e24eb206cc0bd07d6006c43194130806036406dd4ed16322a7c55b8af316560bc42c3973281b302f484188630056144c1f583cb0472213ca768b0d153e0b8455b402baabe006e56680bd020204dc00d80fb047200ac431884f146e241c51c88d1146a27d44c98a2f12fa259406c801707d60f2c0be840114d62adc5958b0d01b602f484183eb156e21142d787a905fa0cb49c8883903522c8c4ba845f150e0dd4141871083530cb49eb8263150e16ac009845f0916157c27340fb908a0bf41fe83eb1f6e3a1c86188392a1e03eca98401b959a02f41f5908307f6040417e80d9026e06a411c88630056213c51c88d1146e241c51a89f50b5e1fa419685130796164c43f817d08020b245358ab716562c345918161080e10144ba843d11ca237c22f894d138a273c167864d003618e462942c985fa211441c840304c6235c2d589a5110106a642288390f52140c35d8e870b5a543c32d89a5084e0eecad44137805602f484183eb0796218c11c85f10eaa04dc4278acd145a32340c2817d14d62adc5798b0d080a18f44b6912f1f9a12e4433417d9472234453593f5086d04de4e0817d0b4d0366161802ba056040419680bd2106100c28983eb0796218c11c8307066e06a409b873f159a2cc453588531472234451a89f5142e28bc4b289e5145a0c5c58c8ab715e621f420384050b0e239401588e9070a249c4a4842f087a0b2416591850366092406c91370f7e0eba217c8e5085e056c46c924f0fe649c425e89c303bd06a60d480bc860f02f4201810110c608e42eb83070bb10cde05e90830202144c1e588630472214c51c88d103522cc45358317159a10d421b815515790c5e4298a2d191a2bcc25c86471c9106a684183eb066e1b344c584ff2a261fec1a441018a2a02f40d4968121061e7c20183fd07d6218c11c86d5212e0c8418b81008dab214c5168b5d090b121456646cda1060fac281898b066d06a60d48515817a0faca5783cb10c62c34566917b14d51266420851a835302f41f5908310c606a4452905d159a175c24c4485953e29ac55b8aa515e506a605e840303520d242eb85a5091621da0d4c0bd0352425c4208263862e20220d4c0bd2106100c1f594af0796218c11c8853145a28e45ae88d1026e0cdc242898b15c60c8418b88bf04c619ec27f893b1c0a544c9ef94e7039a00b40d443378b562ad48404263a1060fac190848513162b8c33d84ff1c0a544ca738515005a098a09bc853147253b45668a6b156e2bcc09b83368cc74b3c240460388024744a5745598cba3cb4702454d95ca0da452c4515801a466445f8dfe890b262c4c485a4859b253416640fb931a03ec2ea802f09090da631e8af2843329ac5868205953e5e0c57940fd95ce451c58740bd86d23e6c44d87930ed63e7403891a710c608e4456955f10a628d446680bd05fa0ca419281ab06ea1c3400686bb2bd229f4bae8b18817b))) (q (q (ReplayFast.packedGroup 6 0x2b845798b31109628b464680d7007604e45918f0b00ea1ab43cc8a3513ea122c2468f950dc61cec116821d069e52bc54f8b9902b50ec6579801b15c22cc44258a2f17e628d44c980d7007604e459184bd201a28b46468f0b2b9a04cc40086ad0f3228e446889f5159a199c1d8848b2a1a5d8caee84e109c61d8401b80ad0ac21ef47cd918519022d7c1e586a50872001c2aa43b19662035c01d81390d5a1e647ca86e306a3071c39d413982720cdeb708da9295d04e600d884b1472234456696e1151e1c9409c420b8f322b342458a4302732a1ca0583cb1f3500ee00d8ae11662212c51a89f5132628bc4f28acd01ae2c64bab8139156e00ec203840504162c8c5308acb01021dac4728af3249e57742c082ce841704e401d80d7034252ba01dc139156e006cbab8b1915c22cc44258a3513ea264c51789e5145a035c01d8b2314c21a640408af30416317425b83370ed60b3a105c84b145e279451a899313ea0204579876b0d3228b410584b7059e0cde2c0887d2bba0dfc92742cf8a6a0a76281845081031a64ada84bd041500ee09c8ab700365d5c58c8ae116622b3406b86670dda0b3c420808107de212c51c88d1145a2d7451a8a17145e2fcc1b082f11bc60a7419b858110fa100cb8a95dd070a436401d869d216a43ec92790c8853b212c5168b5d06c24a0403a8de305e228d44c98a2f12ca2fcc4f2866710fe0eec3278e050baa174406a84b30bbe0eac1d8930b25fa29ac62f829d0ac201ec5a840818cce035c09c82cf10821acc55b801b16322b84598884b145a2d7451a8993145e2794566873f07de59e43de86ed06c20bc46f192811c9e07343e792710e3e282404084b31ec2082a167cab700365d5c58c8ae11662212c5178bf3159a21fc4008af32ec60b3c1f795dd109628b45ae8a35142e28bc5f9836105e22a9401d872706a20cdc43e8317070a5c8c3c1885486a3212c5178bf313ca0eec86c8723216a23c2167cb1915c2212c57986ed156e28b45ae8a3513261cfcb3c83ef06c20bc4727872724e104e600d97571662035c28a86b309e20d4409c801b2eae2c64570884b145a323451a8a17145e2fcc566880115e6577409882cf07de0d842048317085d0d462868139073a006cbab8b1915c2212c51a89f5159a21fc4008af32bba56d459182cf06a20fbe0d08a9e86a3212c5178bf3066e28e44688a2d191a28d450b8361062e217c8c29723086a1e0c1ee42cf86a20b3a09cc01b2eae2c64570884b145a323451a8993145e279439f967902720fbc286851594c21dac4b543ef854a2b844008af32bba04c493888e5249e38fa09cc01b15c22c644258a35132659e4bab8a3911a228bc4f28acd02720fbc3798b2314c21f1c34c87830f021fb410584b3168e29ac1b690d30876055447343ef80365d5c58c8ae1109628d44c98af307de006cbab81a10273006c58c884b073a28e44688acd10fe2a7c1b081390a1a2c8c53086830f021fb421a90d307b9143635984f1908253c2276ca070f9d04e658c8ae1109628d44c9880115e603c4aee813907df2c8c53084bd0fd64c2a09cc361109628d44c996790f7a0e7451c88d1145a32345ae88cd145e2fcc4f2873f10fe1bb4167833710be461493884351c9e0a8c09c914307b90b3e359912d059e0c0c329865107de03b491e803284470bf41ba81c70445136632785351c0a140c076802686a31f743ed842706a112e65618032885f23949279722884f194c01943bb9f26209c412849b17023394aee86370f06271a167c6b306a244b416743518fba1f6c01980f30572140c3a8937c866f160424e9008833f4f5c9e88147033d0c0e5ac8a32859f16b4281850b16e6009c4f980ed1481095e12e8e4a82b71ab43cc8a1b113628ec2818b72827320b4179964904ad035e59580d729da006c09c8b3110c62b3455b8ae1109628d45168a371472285c4fa890711a20c0c19b97250ee20b3c42283bb16461a844ba8bef294e12cc25b81cd084e1004203840516a2236c17e80f906b20d44535807506b601640ad80b2884f218c5708acd084e184c54382cb1fda434ca3d4427908a2d1c4fd43bb8036035c09c8b3106060cdc1dd82cf90c62b844258a35142e1dc45669725147223445168b5d13ea2adca7694af153e0d841788de308062a1c1678b2312ea38ac9c58f1d26ce23641e786e488070d846f182f10596419c85681d30876158462f959d16a10b3e17881c7059d0cde18188630cce035c09c8b31109628e44688a2d16ba28d44c988cd0f7a1b4c3e087c3066e0eee17e8b8c866f21043558863156e2b34a578a9f06c20bc46f19281039a45bca0684b3150e0b2c85681cf0876434c1e6959d0e8e24a45a8430390c6035c09c8b3100362b844258a3911a228b46468b5d146a233450b8a2f156e2b34a76880106922bcc37683032e4a1dc419b832d067e184c54382cb20ce15841dd8131080a23a45a8893511b6078c26f95dc8777212c51a8a171a4a1dac51c88d11a36502a19fc6ab0e4a240219bcbf310c62adc56694af153e0d8417880950e4e433c879973086071aac3768af3003620044318ae1109628e44688a2d191a2d7451794ed0cce3d9c3e188a915e62fcc4318ab7159a52bc2428a9f01520d841788095219e378c393928121e61d1c49942cf8d562104392833f02c644f2146c6211cd1) (ReplayFast.packedGroup 6 0xe140ac807d06822152055cb23002a006c5708c8f098640a401f8b0d145a3234b8d8a2f13ca2c643bb8acd146e27748c48a3911a228d44fa88cd047221fc1ce80ab14d610bc543958d07de459a055ca2d191a006c57085cb00fa0eea044c239010e006c00a8acd15c22c3451b89dd231228bc4b289e516322cac34d877701120a9455b80ab2eae3474672876b0ef22364462890b11ea044c78e80e19a360382089cbf312fe0be439140ab961a02241528ab7145e27945708b2b16321ddc51b89dd231228e44688965015205846a280ab0b0616142ca94691d2e14648af876b11b242e444d890b07960382055c2a5156e28bc4f28ae116562c64516869b12fe0e1421c82f9153e011c1f58a87080205740be83151a35022651789e515c22cac58c8777146e27748c48a3911a22fcc516869b10022bcc4bf9029191e00fc0448ab7045a0bdc54f8047150e057446c8855267a01f44f484bf11c9022658c869b04f5021e595808729da006c5708b190d36209cb8c40879656021c2128b19164618ec51a89f5159a02241b6836114d60ec454f40899656021c21285af145e279400d8ae116322c8c3bb863b145a2d7451a89f5002a2c345668239034616140558ab7022629ac1d88a9f25020b84099808918be23e2089cb2b010e109400d801504722b3458681a301562adc4178a2f13ca2b8458c8b230eee28e44688a3713ba241c51a89f5187a1a6c0b08153150e50f40c2862b079e3d8c02c8677087a10dc0898209041a41141d288ed1ebd06162c28583145e27948af8bc682a7006c00a8acd16562c640438b23161a05841a084250472068c0558ab7145e279457087770c7628e44688a3713ba28d44fa87e90406054c42282fd1072061431583cf0cee25dc93f84370a721fd44a6418591b23c740c286bd090e28120a9cab71472234451a89f5159a2a7ca57898305c2056c62f894e815720bc58c8b230c7628d44fa8a2f0d360054586801b15c22b3411c87e9015629ac1d88a9f085e359454385412ab2075c39886031ebe08fc0d7890e81570e742d78a2f13ca2b8458c8b230eee28e44688bf310fe05840a980ab0c560164bab85a082a72c645918161068228bc4f287771472234451a89f5146e2a7c4c181530482236c1019559208e35921a0ca3911a228bc4f2843082a705844ee89070c56016433b87d902a509061ee927c834728bc4f28ae116562c6459187770c7628e44688a3513ea2fcc516869b12fe0bbc21a8845076220e45358161132e02ac55b82f905ee09041ba8a872b1a236418a837f08da381444d86bd07fa068c1cc95a284830bdc17c89fd0d360d042d690a109d21de4120874c815721fc1ce80ab0802104a21acb190d3628bc4bf8a9f05e25c6455b44318ef214645e2442580362b8458c8b23002a2c3434d880115e6191415681df07772adc00d8ae1002a2c345168c8d16465c6c566823910fe0eec309836d085e29aa0efc69b055a28b4646971b145e25fc51a89f513fa2fcc4f282f905ee090c870935103be373c5a8958d1e42185a121c4c3210a001c12187cb133613ca1ddca2f13ca2c645918777147223445168c8d146a27d45f981350d06433c1ee88d906d725dc47242ad945e25fc51a89f5145a0ab48898095086109ee57097191631021e043882729da006c5708b1916561a6cb8c415d8d361de41dd40878c762cac5668239002a006c0ae80470c260dac5178b0d16321a6c4008af312fe0bbc3218645145e27945708b19008e1ddc5438843010e29ac1d68838810f28e44688a2f17e628d45708b19010e2adc17c82f704f627a430b862b0921021e51c88d1145e2fcc43f839d010e1004867842482bb28bc00d8ae116322cac34d8a9f222610d442085af159a2a7c1b0863b147223445168b5d146a264c00a8b0d00362b8411c82a5156e52bc9408075026617540ae84b301524c2c044856511f110e617882a5156d10d600d8ae116322cac34d8a9f159a0d844008af32e3208b2217c38d275110960b0842522f5104e34183dd086d100e1bb834e87df0f7442443eb90860bf41b5883911ae26921ddc1b10d8d021e18283eb010d0ec642292a9012e073497185d486d7126442082fd132220e2152c49912d60fac62380ed20d508e600a82c2826b04d420982a504710cde24b848d06fe23620d6c133035900568158014862b1dac62386c501fe4282181c6510fcd0b3e35a8c5685631ca430d422da9da3ab455b422395b21a6c56a421d8c9e33c2105c8450c9e36ec88885d083c3193c2e6415b8876498421b41398a6e14e464740d796b20c0c0128450815b148c2928d2281570bfc0f04087a3a24f5c4d3928d2a8100ee31d8d8e802b218c06b801b0076005404384011f360cdc1f58a8f295e1cec42282b10445021e00a80d700761e6400d8ae11662212c51c88d1145a2d7456680871f360f2ca058a872dc22adc0568581193201541e596a12106071c54f831506c24a0494c8437015629aa056c799059d021e06b803b0d5a1e64598848b1f2a1b8c1a8884b1472234410540158076006c5708b31109628e44688a2d191a28d44c98a2f17e62b3406b866710022bcc09c8b232b9a3c2c25e8133201a0ec40ad97632bba13842718037015a15847cd91850796021c46a8915002a05941b5843c810f23dc4728409010d056e1d884010036)) (q (ReplayFast.packedGroup 6 0x45600a83f5022a226a0a1c799002a2acc0a1436d856a065c954434186820c267aa830886bb0dcc17e83411eaa04ecafe93bc86831acc94689630cc61c3218ac9a505590c36359884105b720e439e830e857f22fc73142af8a160ae2156c6d11c0a03cc01942a595563394551429d8a160d7c2444293a09a0ae2140c5ad1c0a47a4ab9427b802a0f9444d8f9d061a142c284875916de2f4456e4263899a0282121cea72a6109062d282630b4d08fe75080148473160472e422d8b0e2bca106d42900290826320959d0ce5057e4b8912712fd056630a90c6828b18fc55640d785fe0e6c4dd40878d420ab201fc3611c9e20b4672401b932e25e200ac863010e00fc11c801500362b8458685810c2a035c3098c7b01c303c458c40d7810e006c5708015161a18542c080e105fa08e401f8793109e28bc5168bf3191a166c24581451af22c8c8a380d715e50516043801b15c2005458686150b02213c5178bf3106103864318239007e038463d835d010e1e4c39f87e9002a006c5668ae1161a2a7c5438581109e18545178a35146e2fcc46689f513ba166c1c5848b1f2a35e40d58b2303ae2f4c10784db09be0afc37d811d0ce1038604380150036218c5708b0d1632160430a80f081af211463f4087847200fc04380d701c103263e880c881c31ab43c991a700c60a747454087810e218a06bc239007e1e4c0d4803f04721e4c9be4087959a0054586801b007e08e407081a1010e057c200879308a2082428180d726e2051432e40d78f261144281802502b2035c9d682af26c104762a2811c810f2c6401f80e103422c8c34c80871095057e58c884b1472234451789e51646056455b815f0d062c643c9873f0fd221fc22885131e2e5d5c71f40d788a2140c012802305fa292c06b93ad10661aec4698e8e84131e4c50a845082b31e4c0a681a915860c145b983c3078e108412a8033004e142418640e1807e1cfc11c87e9002a006c43f8acd15c22c3458c8a9f06c22cec5178a2d14722fcc5ae88d101c22c8c0ac94af156e1a0c578866f03b6057c1048ed30419057e0af83cf086d08369ee8f172eb9082634c8f1d21722804bae920b093a1e3a0efc82f07d905663c9896a81c308e401f87930fa21acc14e90a4807f218c0ac80e1047200fc3d180150036077ca768acd15c22cac586884b0c2a160455b8a2f146a28dc51c8bf312fa27d448389dd11a216742cd838b00aa122c6bc8b230dee0be48d896a1150e50f41048c530bfa3ec402d84ef0c1d0826543838b065a0da431e863f089e117c53541a3a77e016a0acc0e1047200fc3d180150036077c5668ae116562c3454f8ab70b02185459d82f1145e1bdc5f98b23048a166a070cb2b01c205643508b230d2e22a2070c1590d4220b44158825007e08e407081df295e2b3454f8b2306c22cec3908841034628bc516865b16ba2ebc64b41a38f461c846bc8a1d1ba616b2070c1590d4220940708239007e1e8c00a8acd161a2a7c5918af306c22cec6bc848b2a7e189c44d83cb05c24ca20acc03f02b208fc11c8209045a2adc59188452c7600545868acd01c21e8c00d82fd041a068c6d2844f0c7626943098a87222229ac149884f02c2314c51a8a37147227d44ee88d1113619d41e589df086e0b1420084071e420d645a881cd0f921bf211fc159065a038401f823900362004579823f1646077ca768ab7034600545868acd04721e8c3098a87109e4da45178a35145a28e417c82f717e627f44fa8c8d11a250f41218241210a323a121c6450c86090c2dc8dcf132e12441e6914c83471e8cb5081a31541090668d8848847f36a401f422d908a58ec1828dbb0d5e44444aa89f3134a107ca00420d908a369488883130be61742104c845171a10cc7a6865b013e306a0d1c9891315056607081a3159a2a7c59d8a2d16ba0d8411c803f0f46056410681df29da0822106ca9f159a08e43d189a512d62adc5688de30e5e071c16d81cd046e5cf400b4209959a2a7c59d8a2d16ba28bc4b28239007e1e8c0ef8ab715a252bc178872f190a071c4e88e050d5e035402492c30755077e11c803f0f4625aa0acc159153d068e5668a9f06c208e401f87a30e4222ac089815995e625ac1164113861e2e32070c01b15c10326420930c807f00fc43140aba3325b64193403f9096006c5708015161a2c645178bf311f600fa044c97516a100fe00d8ae116322cac34d8087007e209cb8c94ec810f28d44fa8a2f00362b8458c8acd04720d6c309836d06c229ac54f80471646054c40080c8807f006c5708acd002a2c3451b89dd010e462451c88d1145a2d7451a89f5145e279458c8b2b047202245918777007e02ac55b811301c229ac0a98a9f295e2bc434181db19f1038651789e50eee28dc4ee918912ca05846a283410b2a236471f946912163c743b580e0822716bc51a89f5145a28bc34d897f070a0bc417c8a9f022629ac0a9c3b1056a2692089ca2f13ca1ddc51b89dd231228e446889070d3605841a088d911c20c5485088f7125a226ca3481b3079610f421b820d080e0a02055ca2f13ca2b8458c8777146e27748c48a3911a228d44fa869b0fd221fc1ce897519ca5c643bc818507ba09044bb8cee807f28bc4f2801b15c22c645918777159a00545868a3713ba46245f98a2d0d362004579897f205200fc0558ab703be) (ReplayFast.packedGroup 6 0x1c8e2109156886313a421846fb8e5e136c3b58f6f0b4e16944e893352b4a129ca20893683ab475c00981d51fe61bea269c65702e622c42eb868e82e327e426940fd8986323c871813317b6192a049cac30066194c0b8809301f91bf66218a628def193c458817b0bbe1a3a04fc8450c9e286c2d691e90a16175404f96672a1d1bce2eb864f050111a645889d91eaa11a213dc7d104f5185604a86152e6105de20a911f02ed1b9608a82b90a1614245b78a12860b0c144228dbb1b2e1abc88886d7aa2626fa36aca2f182a049c71845dd8c32177471846cd8fee1fe446d44b9a60e21aa166c9db022a286c25c4053859a105402984c92d09079e18289db03d6079c01994b70f5a2552360c4151aa90ac635989db14364f840198bd11ac6096c360428b8fa21acc8a9876105164bcc15846c18906142caba4053860a211467f83b91981013e029804e8d7b014c79f408780a6021a19bc053066d0dfe029837e8d4f014c638415180a60542343c053114d1a0e029896e8c03014c4b4432f80a60cba008c0110c010b8602982e08ceb014c3a7461180a61842337c05323cd025602980948ccb004461145c980a6172211ac05304690e1602983848c9b014c6ae447380a611ca1abc05306ad191602990ca84cb014c13246418022225a31fc05325f118f602989708c73014c8c3463780222502315c05321b1050600881408c4f014c673462180225e7230ec0110cc9186e00896c28c2b014c879460f80222a72301c011251517fe02990de8bfb014c54445d980a62d8a2d8c0111125167600896bc8b2b0044913458580a648922bcc0531a5915ae029891e8acb014ca33456180a64cf22afc053145115560298e9e8a9f0044b41454580a6491a1d3c011074d07c600881f08a6f0044ac9452f80223d2214fc053053d14660298cc28a2b0044a4444f380a6439a278c05326d113be029923a89d7014c91744e780a648a2271c05323351386029911289bf014c5a544db80a639aa25fc0531ff1125e02986c0892300443dc448780a6248222ac05312fd11460298dfc887b004445a443980a617fa21ac0530e9910c602985fc8757014c1d5442f8022228a212c0111141104e0088a68875f014c1d743a980a60ea21ffc01107fd0ff600887ba87ef00443d843f580a6221a1f7c0530e910fb6029888887d7014c44743b180222a121a2c345022a2f4432c83b087cb1e2c3b9412982521a1a1eec011162e38c458043cf822a0d141e6ca450cb90d160d4811526fe0f0c5138b6e83bb393c0ee8344878f014c3c4862d1ab906a63ca81a8877726941d8c50905710e962d88dee8733014c3c5888904ea1b1a166c5d7108a0c141dc82cc86f7175c32781e120362114140435d8e720c3e45893711032206c2b982ba848f014c46c84eb1286091a173c0530f0a188c6ae42cda02a1732153ca1f2b0d0a2e4078818850b276c5d7828501b3175c06c409b8bae026a142c729108645249928a490d6a405c4de427f8ed63a8c35987d10ec61d8497996950c3509ee3b18a3d10360a9c173426d8a161da211fc013055108ce15e8b0c81371ca441088410fa23c944718a491e8e405404d85d0841b0444363964904ea18d20afc0530b02057a058c011016105de3a190d482b322c40bd91e10e81053604b826d0e8104560768e5b02990286050884a820f1c9c2df40f5949605da050c039145d02760088b36811716b428589f280a700440294063835e083a027cdd7169500560b9841d08d1004600887ab002900ae1bd8381002e333a008c863002a2cc41fa809d002200ac0458373038206dc7cd8da9197d00ae5988011150e212c51a89f5013a2a7c015804f16465354595827b0e76018a027c115041a004404e801507ea028400c804f0bd64e14069c38902ea01ac06940a1813a1aac0088a87153e0d9408a820d1662212c5168c8d145e2fcc5708b0d14d6028457988011a96172c4cb8643109628d44c988cd0ad6004c5f28875091609fc4c28214805700445438a9f022a0834598884b146a27d4570809d0d7e2c342c086151b12122c0158b2329aa2cacb6986ad0e761b8a015c015161a2b845438a2b109628dc4ee861505162a7c1b28a2d16ba28d44c98a17085a1aac0ac8af3108253c455b856b0c3a350417886770c76190408380f5015200aa07aca6b0be6004c7cb85cc80230454570809d002a0fd41068b0d166210b410180f5252e08fca228e21070e2a7c8cc8b2300aa2adc236884b145628d45168a17132627d40088b2b20ee53b435089831c564cf41664115822a027600a83f5041a2cc458c809d011606ac9098b2b061e0a1411943419f3e158a142c37305fa0d041ae41f9850a258c09d409d841a0e6454f809d150e0d945988b0d002a5d5c183856b17ca07e45354399953e02745438365041a213451a8993002a0fd444d819b14d61dac00e8a8716622c3439e88170ad628943de83988337178ca4c819b0e190e660098be509ca122c259883d1175027600a83f5041a0272187c01507ea027604e823391361dac00e4143894a222a008c799112a09ec10681430d5a2c345988a8f0ad600441198f9a848317c4120422f91f62b82027c01507120fd45c6830f2556226a008c011045e013c2734233802a2ff41fb845514ea140c7ac96d104650e2e7aa89fe81432e3449c85f30141))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc61b838307d904961b982fd1d862bcc45886850bca396c53585b717aa049400a82a0824b179453587e90cce2bcc1728741150d027e33382fd109a28bc1b995811656164c4f28c150732027c59888290efe59241c983ec813f286c7aa837305fa3b0c72d809f2611031e17e884d145e0dccac08b2b1d8627940588b0d1cb60f1c36a809f177e0fe4a4f8027093e245c94681f8813f140c4c580c7064d006e31983d510e5000658c801b013a027ca57800116462b8455b8acd153e1a641e882f10d0e21345178a2d147215144f28c1512ca13845ae88d1073233d41d483ab024a3b2a04fcb19013e199c00d800116462b8455b8a9f0d320794178884d0efe1e245178a351662138422a89930b02193c37b975714d6005c68e82b702a22a1a15bc8b105ca1b2c6c382b683bb441cb31910282a306bc898899f22a1027e58c884f145a2d7451a89f5145e30544f2801b00022c8c57080b1161a2adc54f8699268a1fa47ff83c705e20e6400f88d903ba115450787151e39006e04e8b1902a2006c333800116462b8455b8acd03ca0e8c3b58ea30efe187c04f8b3082a32c640a88b2288f3160430f9103070a015c30b415186e6006c33380010d3221345178a2d13ca2fcc60a839915c22adc0f2877f166205440ac85810c3e29ac1c2845505f2185a22bc68511620dcc00a82b683cb1a644268a2f13ca588c326861f03c90ade3b58ea305434dc440f41e5909a28bc4f28699182a0e64516864d07da38fc1ea8393092a23647bb837e82a31dac04f8ea28037027458c8151109a28bc4f28c1517e628b40008b2315c22c3455b8a870c823e3c34c96231ffe23140c288f5070a115469e8d8905f2006c02d4151800205440d9cab70c820e8c5664151908a0bf41dc8001109a28bc51a8a2d13ca2fcc60a899313ea2c8c57080b1161a2adc58c86410fd23ffc9a286990c9a0e641f28a0902a206cc2c081e501420e1400d8d88836721140a989a50be617320a8c69909661bd49a896790f990006000809c80c722c403140d989163a6a031c5d700c632ac7aa40638d0a0dcc42285d713c21f84984802526c64e2415b90148003036400085d7109a28bc51a8a2d13ca23344fa8b5d02a22c8c5688a9f156e2c645438d6505de10b4178869903ae3e3c5be81dd0676350c22a840f0a8611e4020962f11d2018c003415181b2213451789e5146e00042eb86670f2601145918ab716322a1c53582ef0d323e3c5988151159a0e8c31286230b4a237400f848b13463dfc0d7858d08aa0be48af82a10ada2f920a8cb190bae485c17e89e106e656045958e5b06b901162eb80450b4d036606c809c8233070c0dc898681b306cc00085d7156e03644268a2f145a28e44f28c1512ca2d744688b23153e2c6417886990c7a0e641778b31023252bc5788acd02a2076c1e8893d240a1dca177c77f112104662f28118836700042eb8ab701b206cc101884d145e28b44f28c1512ca2c8c58c869907322b341e8893d0c4a188c2d2848b0d924f7417b8385031217ec1d741b386ea175c90b884505fa0ee41fc901500661c442e6856f0992115c54141198b4a213451789e505ca0e1c34c848b1c7e1b243b58ea303564d6c7f481cd1d5e46a45f640d981b20002022c64f242e539c702400182320274000884d145e27945168b5d146a27d460a8ab716462a7c5868b19150e359434c82f1078e3ffc7c78d4316fa236cacf400180022adc1e88119085a52bc426941302f9000608c8ab7159a000458c884d145e28b45ae8a3513ea305421183d307aa2c8c54f80b1161a1a6417887e9078e49540ee845511ba23842c68a0d0e2900061c38203023216bc4268a2f145a011460a8ea31bae08d458c8c1507da0f4c1ea89e50b261de436286c72c920bbc23993dd11b2121c0008912808b213451789e512ca305451682030b261cfc5918a9f01622c3458c869905e20f1c7ff8399090e231446e88e111b21644495894903662f14364876b08e6174c48983cb008a0a7a2e9c387122e174c41a903b07f2140cb6845d3870e245c17288391d1a46642e9850b2da2178c9ad4119813a1e6408c884d145e1e4c55b8c1524463a8c1e8884505fa1ce40be84011f6e3a1c058950f0f4224fc88b47998232213451788450f1e2b323c9c36d1a311e3e17e83730f020bf47db8e872a26546a08cc84d145e30543c7842d156e488c08c8ea28f1f21345178c1506ea0bf43c18423079657dc192878f1d461de41ee478f8372211418c4783959a0dd442282fd07f20ee44d28a150f032c643bcd5811655108e31383ff8c322c3208cc375108a0bf474388391f6e430c48b950f084654c408c83fe8ebb1d7415c47738c46189446c8ee90ee51dde28585ac8db7227c36d810b11b50f861f08e588ee7250c14f47718d5a1e6c2818a1b14751d3e63487488cc3193c26c86610a1614245e8874e8c2b1c9c30a42c78f0e0b1c1f682751d75159e3c285670c9a14845f2476d8a7e00a23b3ce3107ea187c56942c183ae28bc516833308aa2d743e282c1067510e68dd843901ba22f2138c7870fe609c41f647598a163bda3a7c3e11c4e27ca3a6c84510151d2e926855516551d264ed8a1b0065082e2eb820b0de519fe25385030cfe14ca3a3c3d50c4a24723a1c61915a51d0625e81d48e5b256442845dd80261772072c0e50785) (ReplayFast.packedGroup 6 0x2ffc5f9845516ba2cac2cd869725761e4424586e900ea06ac06893bf14d500de022807715c2160430f8b23000202fc54387e9156e1afc19681950cce08c4579953f15d2214425e848d145e28d451688cd132627d4646863917aa39247858649006e07547734077800202fc5438045156e2c8c03b8a9f05e2020c57981250bca29ac4ac8d28824b2bcc2c38b0d109a08a43158a2d0dde47fa041cb23017e2a1c54f81d705e21fa42169413109a556451a8a2d081a103c466899313ea2d7412592ba80ef2c8c0008045057604945868af3109a0da42c391f11459011655b8b23000201dc598884d145e28d45168c1513ea2d746468ff7008a2a7c178808315c2006c2ff93ab11b60604579872703a331ccb9c418180ee2adc5918b31109a28bc60a8001008a020c570801b1fee17fc46d8a9f05e228d44fa8a1713fa04e45438181116504e6058864f16622c8c2168203027228549268b2b20ee1fcc4c18e3882732cc45df9549252e46644c584e90a161d2a041c0b12abe043c42383eb0691011603b8b31156e2c8c4268a2f182a3fdc5168c8d146a02c43338001008a2b8400d85ff2756236c46e89cb01062bcc25e95cd1e160d2409986ad03f231cc3258bbf0272555439d8c9a81072b841b982fd1646211410e8a6b284e020c54392a70ac6004c0d5846d17a632440e88057000d020e1b9821d0c9e211417e81c72d420ee490896bf089a47f2022c0b1024201141a481f9089501de55b8b2300021afc3f480bf150e0a8454f8083023a01dc137c72d15e501de54381d705e21fa4216801910a228d451688cd132627d45ae8b7d25761034207807501a229ac03b93be81a305ec1c485df01a1092e5918a87153e075c53585e100ef11fc03b801304de58bc51f85430a76139208ecae103ae0bc45868641109a5564313864d146a28dc206840f07aa0f4c4fa89dd0496463c28f85230ce2362408e84d08497213451a89f50d9a55ecacf94a6810702fc3f4808302a2211c125408396462a1c54f81d705e22c344269559145a10342078b5d191a4aec1c18af3010616d42af438396462a1c4268a35132623345868a9f03ae10b4a098a6b0bc211fc009826f266658ba150c001017e2a1c3f48ab716461afc04f819505421a14579880110a228b48f984d4832b2b841b982fd0c822134313864d145e28d451683cb07aa0f4c5f980c506465ae402a81ab0b4234f42918473105623648c781950ac1027e1c1809f056d138e25386ad0f360d420fcc02303f111e62858a7683f31ab414f850303f2425492141f9805e19440fc444f8796136a1a8c80306a21ba2211d4e705710fc6011802102f21a5215dc8b105fa0dcc3428ec30f66112c25391b10b5614cc80c951309f21ba47aa832108ca118c0b982ba8607142c8cc424b91620fac09087b3028600348d881c10d6246642538eb517862efc171829104960c0c2b980330ca64bba181c8b1205a0c0c345414382420fc43d984050b5640640a14405894e129436f8c4a82871ba42d5843f2a2615d427f903c824305e41f98071024216ac180814287e31ecc40189c9106e1ac480c95150b561b645e143eb8d5a3a3450d870109ae1d621d2c8b106e6008c0bc930913b23d521c1c68506e60bf476187b30896129c8d8853315be16aa170c0d308960dcc14f850313164ee216bc37323860c4c06987b308961b8c2519358856f0dcc17e8ec30896129c45d414d829a1d12118c0bf05fa21141b9815904622172150c0bf0c9e21141b9821d0d0a2174a1385631416112c96984ff05710a7e01286ad212a140c99342818046211417e82b52632113c6f589a509f607e692082b883cb1bf453f41518bae27849e3802508960fc40e488b10f660b8c41f829123323abc5e08a11203240545dc8cab18020b5a092c0bf05fa0dcc761844b0f66129c8d881b6821f175c3278045050102ce1c381c7223201c484a85a8813f504c17e89b08003027404f800116462bcc55b8b19159a1a641e8884d074628bc51a8a2d13ca30544fa8c8d2c924dec9118cf5073202cc4008ae1070a18cc5ed83e511b22824306856081672c6404f8b23109a28bc4f28699182a0e6455b8acd07a233d49bd83a32c9228b46468a3513ea00045798125016601342c38bd50c4a283422a83850c1a2364085c2f9117902ce3338593159a28bc60a89e516461a641cc9649146e241c5168b5d146a27d457986352abe1514087810b090a29ac20080b9016601d425e801318b62a1c0e68c04824b2c64591884d145e279434c8c150732488c1d19649147223445168c8d146a27d44b283d115e62c3421182e11ffe30ec1f288d911f204947c584e3097a3de2092c90b0d3210147c08b51098a2f6c62d85bb105e34047c28124813f027c04e410587a60faa04fcb19013e00045918af3156e2a7c34c82f1109a13c45178a2d0abe2b844f28c1512ca11545ae8a870732162c2c38589074a076c6808007124e251497f8bc5240a30dc3b58ea30f122cc42e988d9079621cc082829e824b06341d7409f96322c8c55b80010d3221345178a35145a27945f98c1513ea32341cc8af3013e20045708385090e588c00d82f911b242845ed885513320dfc5d8847909ee130c23d409f80022bcc4268a2f13ca28b46468a3513ea264c4668c150d320dcc17e95811656031c04f81251662)) (q (ReplayFast.packedGroup 6 0x2c43278e05142a5afc47e40d582da0c32024c00110820034359804905b50346327801900022104047904d0baa12cc1c1408f8712177c0bd94e101a10126000800d0d6600d402486b31261012614e88ff096100d61c386b3055e2efc23c808e801b00344268a2f182a083c000800d04961f443598a1f0ec64a340248e05001a03d4a5780010fa2292c50f824b109a28bc5f980ff01aa305410a8a3911a228b431d86532b762adc5668b1915c2312440080350a8a488c907878901520e1442a4049949646643b085030ec60b44013854f04a6012419440f580021f4407a40d580020034125884d145e305407f82150fa22104327837f021e1dac1f6861d01aa3812087c0010d66043a1bfc1a100010b4652580e72b76222a10ac42504fe5e8a07cc0f9255207d462a96d92a6d03fe006824b109a28b45ae800106fe068410a955f0909003600083a1001a092c4288a2f17e6100c3b58e5b080e4d1c07f8851145e2fcc51b8907145a32345ae8c1513ca0fb455b8b1915c22a1c5358af3153e0f4cb3b8ce50026172c16885be880f396c1d28cc488070e84000800d049621445178bf30fa21acc3b087631496140c9469199177e0ca402a97572ec50fae3e88a50801b1f441d7829b0f2a396c3cb8bbf00e24d1c2558a1b0b5622c499681792c3a003412f8b1329390a6e35982af0ec6292c9469199178201c414d9512875f1f44359816d149d0e861bf800087072a1cbab8faf14d502661b982fd0132287c184437f90821f4435981a11d1a1c0448c87570a161ca40fd8bac841f1dac10741f18efe07c21b5c38505f242820c9cb191662064c5704339909a28b46468b5d145e305455b8af316322cc45358a9f0b0e20a4173807f05e235c42dc862520860ce47fb9050855f1acc0128a3081330dcc17e8843143e3d5448487e12bfa27fc8a581f5006602640a482ae869b210c56442d99ee6193206ac0d512a50b1635596f88583213c5178bf3182a166caad42a19116156213bd4f309b509be310861f2e0d092e04680008463194c4ea4229916205cc32988ca836306c41ed42258cd238c455f4215909e2adc5178c15084a0004566827f2445083ea588ab6832b21445178a2d032a11520d9c0df0e7616ca0cacb5d191a1bc20c9c61f105106361ba821082fb213460b851882bf028456d40b3897a2f540594105982a2fcc30f8581012a29343be8104816716dc0ea40898142295a03bc975287a177201bcaab07320f6a000c09d006e0004059808916462adc56680b1166201dc1e8884d0d5a3eec1d182e7145e28b451c8a9f0c4a187c60a8c8d11a22b849118ff70506557c3b588d914d605f4472815f023a2f54579415faabe071cb5086e90b460042044c0b3006e00045918ab7159a0f440448a9f295e0bc4aac8a8718f62cac350868715c211ac53582d90cde2c3457985d713c21bec3d993c7005e195c64389ed0b990226566808901fb1814570408987a21fa435f8453150e49441d18a2f146a28e430c86230c4a305446689f511a22c34911955f14d6004c0be80fd231e236c4bb808881fb0b1413b8214816700dc00080b316462adc56680b116620f44333884d07463eec5178a35145a28e454f8c1512ca264c4fa8c8d11a214bc9118ff705061ab4022878515e61b6c5af80fd15c2200431993ab1216250c1bf8193105a1a941d483af117a04c47c282251ee103f65798b310f0a1dac05886671646164c31a80ff0d4612f41a887ef1c750376a078690816700dc00080b301ba2c8c55b8acd15c203f454f94af05e255645438c7b1656214435082f107a228bc5168545182a25948848b5d24460ea42c18ecb062206342b040fd959a0f445708b230cce057c59586a1032a2004579884f145e28d451684db182a27d4646801b0622272c07e837e832b2cac56683d1043a29ac69c84db145e28d451c8c1513ea234400d831102fa25d41b5417d880e48220afcacd07a22b8459187e90d7e1cfc0228c7b10022bcc543884d09b60e8c6c88a35147214943198075119a23448c7920f058a09dc200820f255a07342018a6a821f292ca0e40dd816600dc0d940b38fd200dc00080b30cce557c087884f146a28b4466899313ea2d745918a6b15e6121425e8453150e004c1cf84e503aa14ec29c9004816700dc0008b23156e2b3458680b3153e52bc17885e92ab229ac2358a8681672adc56683d1161a114c5439251074628bc51a8a2d147218bc60a89f5191a234491180b315e630ec06e8b2b287a1b345a884c50c861f2480240dd961a18bc3168acd084a1fa435f873f10ae463c3de85c90cd6401a059cab724a228e44688a37120e28d44fa8b0d065a0f442d79413008a29ac0be8b2b080e25d422f4037806e0272022c6ad069900de0008b23156e011401b8b31109a28bc1738bf3182a25f47fb80770e7e02cc570861f0b024eac883801b13320f2c46e8181153e0bc431e84df02be1a9406e84390a7e4e920c0c0c5024b015488140b380ee2c8c598884d016202cc5438083153e0bc408e8af30b0e0b0208ec5d713c21cec2ae408385fa0dcc76184e3089501de5918b31109a28bc4fe8c15249a2cac83b83f507da17642aa86a1074217e426f4037808a2adc59180010d7e1fa405f8a8700ee2b8430f8037153e04741378a87153e075c1788ae10b0200644288a2f145a) (ReplayFast.packedGroup 6 0x50e39089c923322e3410c40c9a0662efc39082c5004e01c418089230d56050c2d58a6f0b4e12941c49199111617c4a988c9d0b8a11d2020c721058a1f440328f2b1e0e3d648ba80c914b61c6201bc5a70b4a01542458e9714f624bc52f400d801a01044268a2f182a14bc020800d006e0c1a073c37305fa210c0cc83091be22862063c37305fa21041aa8c090baa1074af84037808200344268a2f13ca05f41e58001006e031c058955f01ce210c17e837301ea084406293d727d6544c20e931481cf010419c40c7806e0034020884d145e2794751864d02fa0f2c00080c701ea039a01bc593008200340be884d145e279460a842d006e0f4c751864d052e199c1c985211aa10a5e02080b084c73a8c4f28c1507da37a413183d115822ae434d8ce484c72aac34d82a484bf164c34d8e97041a092624586671175010655b8041001a3a8c4268a2f182a52c210fd47710a10106020800d109a28bc107c9e502150826458838900d205ec16e82e313b2119401981470ca6032c26a806b1969073e17e83730d0a135432986512601042ebab8e9a81fb22c442086090a1e15d4295869102e61aa206dc64f11620bf41b986850d2205cc5d780db13fe4c2427d91aa81b721049f8858e809b3a8c320864c80830134020800d1d460004426864d145e279460a83ed079603d406d80e780021264a0983ff0bae425ca8a8263057d0136000816d0082003402680d101b50136a09804c80830104073800d1d46214451789e5182a10b400084db0c9a00dc1e5811107a603d458c8b2b15e62a7c5438e9b240a21ec29081af0b8103d6421849f0135039e66f838700820034751800107da0f2c0268ef900de1794a4c85e329c616ac8cc8fe90ab211f453685ad1b3e039c88a40d181d24cda020ccdf00022104216800d1d4608d41f683cb0222504c026884d145e279401b809b16322a1c5958a6b153e3a6c902869b05e2122c290848f08aa16ac8af80550082310a04dc2fd06e609ac06281ab00aa026c9028a7b1922297a04dc2fd14c6324453f40379d4608d41f68111155e2aac34d9649006d013600b800d00020e1c39482e5047a06ac4278a2f13ca00f658c920516550036006884d145e305401e80d1156d00462eb9413212e00442d2400d809a00f4006873f109a28bc51a8a2d182a25946468ab7159a2c6457983a307a2488c2c3878b070a026c34e848f096a3f342fb847a8137189431188d902161dca026c03d001a013455b80fd15990136000803d001a1cfc07a94af013621345178a2d147230544b28b5d11a22b3455b8b19150e2a7c91183d10f1601341788ecb12920ea414b81cf0491026e42087d10d661ca404d8c9d207229243ab84251bce4664a89821f042e0c9a07ac03d001a00044268a2f182a03d455b8acd25662c3207ac7d10d66175c4ab89e1242e396c4f884cd2b72545201ec0f5007a21345178bf301ee003201ec0f5007a003412f803d04121cf4000884d145e305442182fd06e62574a8d805500de2cc493a83ed0796083c191420981ea21340068209000203d4125803d001a097e058955f0671092e0b6884305fa3ea41dc83f90fb6009427e876522ea097c68c818c81eb000407a803d0619064e4208b7a81eb00f407a8193001903d601e8001018f02c42eb89e10232255c1c388412826169400b857d113a00cc0f68e54807b003407a824b007a1e545df8e5b00e20314063403d81ea003401e824b90a208265178bf301ef2b84bab80f715e500f601e80c780020ebc07a842d001a21345168a3716ba323448380c70cce179455b8a8715e62a7c535858705e226d403f85b70026191c62190430ad1031e4268a3713ba28b46468b5d145e305461e800d161a2c64718861906d211441e38ab715e62a7c3c58d710ce60bc41048ed6807b00041d780f5042a03d4006884d145e28b461e8c1512fa32345868e310c320da458c8af30f163b3c25f80c70d4e00f485a421586e60bf476187d111621794342834d2b2e40b4a8d825f004e544c280876481eb003407a80e195c2160430f80e081ff187c3a140f5801a03d43b58e5b00e2425c1ff864c81eb000407a87d101fd083e0d5819b950e324453540ff90821acc24c81a10ec61c040fd891881eb1acc39482e50136327438b880d0aed00d60d095f2801b003401a8ab7109a28bc60a80d1959a2cc49bd8b1880934b5407a4035801a21345168c8d16ba28bc60a89e50002012401a876b07da0fd41e5811101fe1cf40cd820f156e0f4c5988b1915c25d5c5798a9f0bfe0342107c6b310860bf41b9895d0e1a0cac4c587510cf1066e07f800d109a28bc60a80350ed60fb41e583f50b26066c0588667021f2adc1e9810787262cc4543856714d503fe006884d145e305401a876b07ea0fb408889e50002080c0b68b3116322b84bab85ff0d3d03d61fa83ed02222ac45518aab0bfe035624d869e806b0124006884d145a32345ae8a2f182a27940008099006a2adc5988b1915c25d5c5798a9f1fee17fc3bf801b01a31b141788106806b0004006884d146a285c5178c150b2600d414d87bd16322cc4414877f204609c41f6851d022218d433380b0806b00d40004049801a213451a8993145e305400088410092199406a80f501fe193c50d8e0501a24b4c48440ff801a02c207ac76b01aa0fb41e5866500c2))) (q (q (ReplayFast.packedGroup 6 0xeac0718c150035038e46296ae81a710948b5846681970cfc4558d8508d6165429884a5002e009c8cc8289051e26b204cc08f013209da05bc7251b0a071c2ae84a500e202da04cc0cb011e57cc04794f301960034000876b11562134069955f065a28e44688a35119a28bc60a8099011e1bb448e85250c4a2cc455b8a6b0f0e23745438acd126a004c165828303c5034e065808f0585032e04c808f001a000439082c52066009c03880cb19be08941f683cb1b5216ac9cb804a8197000400690330e420b140138071011e1dac45589c923322e346d4884f145a2d7406590110909032e21284668133337c0658099011e14ba065c099011e00d400040b7a332113c19440998002003439082c5008240cc01380710b5612944278a2f182a0a840e083011e5e0f2c3b583ec811f03fc4268a2f182a02643b583f51ee6023a048c091038e058a047c84d146e241c5168c8d16ba28d44668a17145e038c07f81730132032c3b583f500020034069859507da0f2c0908019022e2adc1e981110cce10b45958a8715c22a7c9d585ff05e2231446d891b0eb602dc535819102f6193c2ef808f0d1a537c15c41218e4a3c6c94b859d14d9045e0718b3081a70264065876b02e6199c07f80e3001a000484a879d0f36059c4278a2f145a30545ae8c8d1662039c00c80d3156e2b8454f8a6b10022bcc9d582f10b961cac39381059396192a069c17907e60e2486080d3038a466433d877681cf42541f986ab0e4a018411040cb8ed605cc07f80e300020034355884305fa0dcc19f884d145e30541f683cb018a039c19196bf284e1b740d085950b3a3e7c15c951d095a302204cc0ff01c62134517809901962b8430f864d156e045c39f876f2ac604140af4117801a0004455884d145e305400d861f0c9a441c13c8bf30b0228b44be8b310f0a46ec4cc88dd150e2a7c4798d8905e2440c35e848d066e000c0d58181000d032e07180ff001a0004455884d145a2d7404c8a2f182a032c1fa83ed0222045c2168a35142e2adc1e98b31146e241c64688cd02e6199c5438b2b15c22a7c31893ab05e2231446d891b0eb602dc53581210323200430a8af2816f004c71b80b71fe61f04399411781960264071800d000222ac4268a2d191a2d7451a8a17145e30540b980ff0dda1cfc0b38b31156e2a1c5708a9f10022bcc9d582f10e561c9c08b40cb81c649340718b310f0a1e1c06541818322068a0b3c8410c9e2e3449c81212332175428582928243210449c85df03c1032e04c800d000222ac4268a2d16ba28dc4838a2f182a2fcc00c81730cce03fc2168121156e2a1c5708a9f15e6006c1788727118a246c0b380cb1f0629aa065c00102422bcc570838902f60604065807528a6274c814418180aa01acbb1848b23625bcc14f80268243193c5c683030b5902660068001115621345178c1502e603fc42182fd06e6046c04c812107da0f2c062832300aa06ac0cd80e786e60bf419181c103921aac18480e72182081c36f84fb25910486071924c823728bc60a8bf315c2043e88383cb03010416592810515b503fe087876b001a05ccaaf800110a228b45ae8a2f182a03fc32683ed0c4a188c6d481210bae12ba08bd1e5022d043e006800102e6557c4288a2f182a043c1f683cb01fe19343118625145a2d7408d9097018a048655b83d3062e236c5358af3153e511c688411baabe248c02a80710242129c2d1844b095e046a090c6ab0b4a22a42eb811b950e29ac1bc8af2821f00340b9800101c6248c42886ab249a041c25384a52332122c51a88cd2abe043c5e08b3103562a1c5358be50fde3aea087c4a7177e12948cc80710b46544c01381c129b60c8c22d84591965041e8d886e30dd216ac2d29513087e0c7c1908501023503fe071800d0002248c07f876b0c9a21345178c1507da05ccaaf86670b26043a07fc1732abe003400080e3124621345178c150242199c2c986ab100608a410c80ff236219341f684a7004e099c08342318ace2a1a114c5ab0b4e1b7c25283bc81ff000400681730242038c07f924c8433544c202883f1ede10fc18f832109fe046e14c903c81ff1aac40182af131603fc013850b080a094c861870b023505ce07180b081ff10fc2d540db9162213c5168c8d01b503f632083f481b71c848d681430032036c07e8af3100203fc3d983f302f20824465863b2d9103fe39086ab0dc654340b940e381c608a416c8001001a08a439080e3235a1aac3b586e3091603fc4f3802f1ee6086411c83908433050c39086ab043103fe07f8f3d15c108a64268a2d191a28bc60a800d00021c8407191ad0286006402082310c9a0fb41e586411162036c07e82090bde08a44f387b302f21a3c0e7c63b15e62004b6440fd82861c84355864f0c1203f40b982b911161eca06dc0db039d08c64268a2f17e6038c000800d0e421aac3b586e3091654340b994870e421aac8d68143193a086649c84748293052448441bb86e60bf40a180190e421aac16b8309193a17aa0b9c7210d561b8c16288b113ce194c0b98231205e009a0ccc84d145e2fcc31396630b41050e39086ab115608840e381bb17221eca071c84d145a3234000800d20662efc39082c5004e01c435580e30b563af4252941c81c703248198bbf0e420b140138071060203144e491992182050c4f3817901c5) (ReplayFast.packedGroup 6 0x41ad800d005600d417e8843013a2bcc07f880115c20c2405787d701ee26a44d78c8d170a042c04d81f512f6372c1aa409b85fa00041ad83090fae1a1404d807520aa3cdc26585070c76156a04dc2fd06121f5c0bd802b006a1a14458884306aa5b2c03596d9099639e472d8507205a15ea018c01500020d6c006802b006a0bf442182bb0bca3b0c4258a2f13ca30540188e5b042900c605f860301360f2c1f6402b85fa0564031802b01a200bc3eb84cf0caa10cc4bd8d93018d003600a8001001a00d404e8b0d01fe212c5178bf3182a00c40dd8cc480630bf41ad83090fae00c41d6849f1a320f2c5df917507da2fa481984fb0ed2180a01ac2fd10861ca40f7938f05ca03a4992816f1bea0b3a006c0150fd20004006802b013a2a1c07f8ae106de025c050803481a30bf41c5402b8e520b94015400d86b6003416988a8817f0ec41b78412801b05b400640158002005445780150002184c00a80010a52047c0688203017e1fa4000835b015204ec17e8313284104ee591884b145a323451a89f51326199c5798b1910022b8425e8f0b0d32338c5ed93510359047e0008015017e037c29440d18002005405f955f0a5102fe0008015017e184a065c7610ec6140c2848577284902fe04e80d1017e00544258a2f182a032c58693db093d02fe05f80d1802a212c5178c15156e2b34320893c819714a400040bf802a00042298529093e346428a81c3023e009a00ac09d000200541a38015000203fc065868505fa02fc00a80d1116202a42f2817b047204ec1f887b308962c8c5798ae10c3e12f4348863b2b9a11bc4db848b12fa10c4299413b8e722c8c5798b1915c203dc198856a817f005400080bf068d04be2f282dd01460824b5484d4817f0054065800106b603fc057c685116205ec8f086910147194421340158146005405f80d116462adc54f8af316320bc419740a3802a00040ab801501a2032c458800106b61794618873707e62efc2ba84d50c76194c2158fa71cb62c8c55b8a9f15e620043008b2a802b02fc17280d10196000422b801501462adc57980af01c71a0c57040af94d62c8c05f8b190b0e1a6434282fd0cce1fa41ad8ec307f2144c25e80e32b6a32246cd856513ee123c32382f905ee26544a588c11afa2684057856d09c9038e59184bd14d602fc58c858705ca199c3f4835b0f7a52cc72d8b2b0f921f2c071898f136e16dc3848d7c81c712f434c89e508aa1b1c37f82f70356219c340935a8147005405f80cb05ca115c06885e504722c8c58c80e315c1005605f80cb05ca115c0688b2315e62c6400a975714c1005634c800106b604bc17288b1002a1a1417e80a307f211a433e84bd0276278c5e486f50f7a52cc298852b084616aa09dc00106b638fc5e2848b035616ac9ad94e703d627ac15c412f85ca05ec23440d1800203441a380d1019600040a680fe81a3032c000835b01a2055c2ef817b28721cda090c8b10bae0dec6558c6f0b49034605f82e5019600041ad806308ae2c8c58c8ae101a21604071c61f19ad034642282fd0772038c80a814d00c60e94172846929b213ec15c96bf25a603142218c0881970004068834701a2032c05f884b145e28d44f28c1513ea2c8c55b8b0d153e2bcc58c84bd1ffe0bc434c86f90c560e6468181db0b81034606580d1109628b46468b2305922c32068c0cb00020d6c0688b23150e0dbc535884b145e048415b88010c822b8400c85eb05c254942bc4121961a2adc5918a87109628bc60a8fff145a2fcc4f2800106de29ac58c81210d323e3c4008ae1290e0dac3154121982a1e3c24f8d1910660f2c5df928d07da1dac53a860281a32c3405f832d019600045918b19156e2bcc34c884b145e28b44f28bf3182a3ffc1cc80d1048229ac400864115c2521c1c289791a2d0346101842d01520dc44b08d0311b5032e00080cb068e032c00080d102ad045e548836714b9034658680bf0196212c5178c150152034455b8fff0227279460a8bf316462c643208a9f2eae2b8434c839909c21684b11885881a3032c000941302ad032e3f4800101a2032c4258a2f01fe02a43c9803915c103fe535836f150d032e068884500020d6c07f81170196027ca1392a70ac617cc4258a2f182a044c07182dd02760f2c320891c8227196470a40cb908a0bf44258a2f182a1e3c08986590da2032a08bca7906de2972089c9091eaa038c7d08d9281ff03441b68281293d034605f884b145e2fcc60a80ff16322c3411782fd07f2009442283b901c602fc30c823501a21f4c27e93ac81ff02fc000884b146a27d45178c1505fa21141dc80e305ca10b41ad89a50f0603fc2f985cd0ba21324501950f069606e49ad40ff85fa21141dc89a501c64aa404b81bd039a175425984c92db254c444588fd142a375c0658b5a81c72114660890881a31dac15e40cb8c3608d204cc3870e09023e455816d01950006000809c8083210c1ba81ef27a20e0448c80170556543a01ac843025e2694063400d8e520b9401580d0800300344268a2f182a023c2978001001a023c01a400d8132023c020884f145e3054006826f07e90036000800d01321c84020808f0ed622ac6bc848b1ee60b0408982388083023c13b800d01320004020808f109e28bc516896516ba36a4a578ab716562b845668a9f0fee0f443bd82f11a1e)) (q (ReplayFast.packedGroup 6 0x9f42548ae1109628bc5f989e52cee126c60a842d00020e7400d863300423a8c04185188037139c00d402197e62794b3b849b085a00041ce80210efe031c041cf3b03621a7a010cbf313ca59dc2168001073a2a040108a9901062c74533876b018e06c479d4083893627940eb86991efe37bc27084b722bd006e010801a806300c404e406997e630540ee4031803200042548ae1015200c40af80618c3e139c58c4031800212a44258a2f13ca042c00c8001095201444258a3513ea264c51789e515c200c439a806101362bca030c38907be177c32784d903860b7c249903b047a02ec2e84051803202c2018c3df00c2299a00dc6270c9a09e4000839d0f12126c0cc4019813a000404180310fd20e2425483df0152006400d817b116209f4034963508ca014420c81ff014204ba041c09d00020f7c1c48737095202a400dc84b003628ba018c09d000200c4254838907be02a400c8851145e2fcc00d817b116201a4b1a8465083207fc07b812e80372fcc4f287e90216006c026c0a115c100c600084a907120f7c0548737013a2b844278a2f17e61fa402680a1003700041a28cc4802b187c132400d818e495c68a4001800200543098015000214a400a8001115e005400683ad0702210c0f793d727a2165c9c1871f1fbe4ff404e800106b60bf4382884b145e00540cf8262801b005400d800d038e5a8418983a700aa1ba4245803101be212c5178bf32ec5003600d8203001a2adc570803101be0334579401b802a0034aaf82c2802b000400a80ff002a000400d834680a34ebc539402195320d94540401b813a0144010802305fa006c00a800106b6020c42183091bd600c40bd80850122046c42540918ca213ec15c4085a9ce4b4cb65408380a2008400d8015001a00c40a68ab7150e2bcc5708b31109628bc51a8a2d17e630544fa93ab0106043c0fc408396461b4c5958fed16be1a842b0402185fa112c01090c080a3005400080ff002a00041a3800106b60144018800d00360bf4184809d16322b84598877f10961a0c5178a1b041d0146018801b002a003400080af15e605341a3401b802a000400d80fe8093175c9e3401b80020d6c00a8019006205ec92240158002006c0ab8049003600540188203001a05ec042805101060272028c0510139021635580990e4a22ac6c281c702c620d407381410a620edc8db8924810700344258a2f13ca2fcc60a8af3163220045709757166219143bf8fe1017d014602480150062177c02886ab0e4a0242028c0490406003455b8b1915c25d5c598877f1096031c2738a2f07aa18c44f2869e8093014400dc09d0036005419f8049109628bc5f989e503de005cb448fa927ae210c000835b01060844991810b01ee14242404083867e20ec08540498036005419f832d0062080c2168001015205341b88961013a00344258a2f17e630544f2804915e62c645708b310c8a59dc7fb88da803700549eb841d1f520bf49f5833f108600c4006800106b6255caaf824b04224c5477f951d064a55341e581ab018e16c200ac001002a02740ab800d002a020c00d884b145e28d45168bf3182a27d45ae8c8d16462adc54f8af310022b8459886451e163f849d58ff711b602140e8401b801a000401880150106006c1ad80ab156e2a7c5708b31249a2cac42580c71af628bc51a83d507a6187c31889fd142e27d409c40ab8bbe071c336817b01a200943cd86e90a5a128c481868d0156405412c888c81a3071c5df9297172240ec8cc9095004e24941af82d516d210aa00dc0830406003455b8ae1013a212c51789e5182a006c635884b145e30544f28b1d161e17fc24d877f017f1a7c0634083802a014601880510001005604e8083002a02fcaaa8bbf00620034425811b03f20d22041c015017e55541f996a1038e0bf4018800106b6211406f83b91f3e484480a8a0311d611142218690802b02fcaaa8bbf07e600c40068083002a175c1a440c79096305c1f640bf801a02fc06340cd813a15fc4258a2f182a2fcc4f28a2d0c8a2c8c58c8b31186e1a6409f8399070a4f72063c09d15c2212c51789e5194d02fe04e800d05fa0fe40188735156e02fc00b89050eaa212c5178a2d191a28d44fa8c150bae2bcc2898a6b16460d2458c8b31018e56d47fb87c70f8a1d1c2db88e6818f0bf41fc85030b5a0404051867d286902fe0a6955f15e602be570884b145e28d44f2899313ea026e5918b1901022cc2018c00d01610056b509019094e4d8c1a8400d800200344578015001a0d1c00040158062003400a800106b6026c0ab88b105ca1ca42f28c310e6e2efc2ba8e3d175e052c26a409b800200340ab800d006200540a1809d00020d6c04d85eb015e00ae751802b163102be172872907d6203472d8bbf00d605d4a618865019a238c7ee409b806200540a1809d075e025e7518b1916562e6c24588ba808314b445d4031801a00040188346806b1f5c2b8881c806300040068157002a050ca09808d1632180c015cb2b2eae2e6a006c015000200341ad802b0c260bf439481ef27ae4f442cb92c1028e44d41d693168057003417e801500020d6c015837d1f0e0ad42cb8df3012e210c60d80f880574f5c9e880410b2e4e0a006c2fd002a210c000835b001a22c4342802b006200d439083f10f66206426a87d702922eba01ac031002a) (ReplayFast.packedGroup 6 0x19345178a35145a18c431980c709d61cac4f28a1716ba1a7c46e92fb092a069439340a7808e557c57040958076000417f838d0e0a02aa040c03b00020bfc1c68705008e557c9eb841f109628bc4f28749021500ee0368ae100760254341403b80da005400c80a7000202040368095002a0bfc1bb831313de2b84579884b018e28b41e58c8d06460c940e096d9094613fc244803b0b59020606580472abe00545798ae1109628bc51a89e5132627d458c8081164502be0c593dc812b00540368019012a029e0658acd16462a7c57085fd15e502560368095015600044f78513014e03043b78787002a08e400c8ae10c3e184c057884a81830084054815e814f000405589ef008e00843b8924c812b02ac3b580150042000417f838d08d6071cb73866d25321ba402a848b0946543442596d9145e28d48628bf313ea2b5ca52859e80db557c023401580020bfc04a8b8d00020084023809503660054036801901a62cfc326884d145e30541f683cb1ee6177c17f864f014e14d4702843d0d1e14ac07696e7004e03040e4832881a70054000809505fe5c9c068c3cb018d005600a8095019b000405fc2ff1719005605480010032008402380950ed606cc053806d02be1e143b78015167e2134517897d017e189c13c8ae10b02000a065c021166102fe00c8b3f008e199c01080a90c3e188c3128621110a2b6c5468a7316761e1c1658a39118a234448d8128802b000400c8021008e02543b580a700da02a417f838d038e5c9cb73866d25320f2c0af86e90ede128ca8696d9218a005456c40a7887a193c2ef82ff0a6a38144ed868f0d1603b42938547238a5b9c0138033018207241268287052102560538095017723241fa4095812a504c7b940a7814e0254a0980210a2e187c2c08eff0e7e0064054815f0efe1e143c38ac115262cec1b080af84ca28bc4be80028157008495840a7808e000417f8377108a4aa47c38723037e315204ac021008e006421e864f0bbe53e429a409185fe1dac77f84d904aa0f9c01c855280eb006459f864c80d707c4a37405b8ed60a9c77f404d88425b92001c0a91a7a043400f88dd133a23cc001805a808f008405840398d76291a010c09d0fd202a401c809100720084000955f008e2c8c39082c5235a029a023c0390032000417f8021008e184c4268a2d191a2d7451a89f5159a2a1c0268a9f03ae256457985df0c9e01ac595943d12ea55ec25984b70b9e01d419e833b08160fea035c771022a025426c404daabe2b84333800113de08743b88af316565734785943d12ea1eda01cc01900020bfc01080470c2621345178c15161a00e43558721058a034c3b58e3100d500e600c800105fe00840238613109a28bc54387e901522c8c0268a9f12b22bcc0558039077d02ae591801900020bfc01080470c262134543804d153e256457981d7161a28dc4ee8a2d16ba28d44fa8a2f182a2b34035941315c21904277864d04ca0f2c13c80ab16561fe4a1e89752e9655ec46d92bf16a212dc8238133034a0cd2055c42505fe1ab408a8e350196154c4d2875c809b000417f8021008e27bc3d2804d06ee0064309800105fe2b84320826507960c94191805506da0e5a053c06b1af201844eb855881370bfc35681fd20ea019a036c5df00de4d7c03684a72c6101ae3c887b307d203b4035830120d5013618987a7093d011e1c681c70cda5082010c09d004200643f480a9000201340238b3f109a28bc4f2809b2eae2b8474d80a100c1026eaaf804c808f0134023955f01c1011e010804d0002011c4258a2f13ca0b340854095a38a024e12a8a9480a32c6460a89e51d462cac74d8f770d36057404a84e1214101363f480a900a201340288019084a00044258a2f182a024c1ff83f5046a1dac14540938042024c425806f150e2c8c54f89591fa62bca049c06f00020bfc1bb8d19093e288c94683cb018e1dac75185ab1fd20f8a028c0210126212c51789e517e6305400c8b19150e2b343098050812700044258a2f13ca504c45d848b1fd2197408a8e9a808f01bc00082ff06ee127c51183cb0036011a028cb0d078e19045708637213213bc46c8f450d8606bc78e8d888043027401087e901520144048d55f00990146010838d0fd202a400082ff161a186413280a10796423c5704021813a006400080212abe01440309757115e087a042c631018e044406a408395aa088c106406185fe045432e87490a063f9a028c0010042557c4258a2f13ca042c08a8a1b0125008600c80a900420144bab864115c22b3458688af014e28bc29b8d6b011a0f64089401b822a006a028c38d00020bfc84783cb238a06a4023cea3018d00860008021109628bc51a8bf313ea2c640238cc502a62c8a018c1b906150086037849f097647140d485ab0ab212844aa401b84ba290435d91c50f2a29d200cc09d0712000417f83df064a0154254801b0032212c5178bf3151500661c4800105fe0f7c00c832505d65b64058817b13b61eb45e881f30065006e00084a901521fa4026801900020f7c17f972707125b9c19282eb2db2128c3d28d79004a0c8c0ce84ff1072122400d88470b8e16b200dc2eb07120bfc1ef83252e4e5b9c0128323033a5b6425184ff0912447c3608a9b09ad006604e8019000212a4054801b02be0184570401b96320064018800100a2)))) (q (q (q (ReplayFast.packedGroup 6 0xf7c42284150d8205dc96592832ce20982005c0010016005457080030042011c30f81570c99011e000803f862a00be20b825b0b79008600a8ae1085a0084011c5810c3e00041ce884b04ca362451782790a4601a2010c001068a4ac2005c38707be0bfc4228723082a476cb4290d52596002c18a401d8c4a188c363839927ba062c0c484870b0e17e421a8aea802b00fc00e80230406000417f80151bae02546eb8593000610a4a63864d145e28b44f28c1507da044458c964907321b1c9ee818b090e0084333822d0419008600184291bae2c6400185f10155005601f801d0046080c001802115e610f4294864d018e04441e58047159a161c30c862307ae2c3446e88d9125624d40178a9f1662005458c402f8006000417f83752d320c9448b80711506009c25085010912135c0178ea90ade4f32023c00105fe011c4238e871f6a02c44aa874e808f0bfc1ba80312d320c9448b808b00e22a0c01384a10a023aa426b8488804300fc00e80230406000c0108acd008e10a4a63864d145e188c31289e5182a2c8c1f683d716322bcc54f88dd0d32161c4958e7b08a9011e01080012caa008c17f8375008e031c1e5832500e22a0c72d802709421404220404780020bfc0239257018d00fe1c38023007e375c00082ff010100fe00082ff07be0e1c1ca803b15060074743803f108d011e4258a2f13ca305471883dd178a2c0a01fc00105fe0e1c761807307be000c20a90d52296456c10b846308c238743448118803b008c001803f008e375c0288529163202ac2eb801c80a3011c6eb803f0046000c00082ff07be0e1c1ca83f900e600ec0d58a8300a2055c02e84ff0eaa05a400b87350de616b40619331134901460398845082a014410b87e0808f2c6400080230006011c0ab864d109a28bc60a83ed079601d408889e50b26080c0378c1507da0f2c00085af04060bfc18a80a918d2096c34b8abb0ed22234303808a80eb0bfc1c3839507f201cc01d89172a261d5418c85a30a02170c244403f8046000c01f80751bae029c58c80c108521934055861900a503061ba800105fe0032055c84d145e0f242d240a79bae00fc2d780230b26080c00180a7298e10a4517864d163202a660a83ed0222279436383992c924f74462859103161152053c0011bae008c17f809586ea02060068b1880eb00fc0118203000600040238019298e10a451789e5182a0fb458c864d0c4a01be311861900db1a7c24585a500a7175c586403f8046000c00082ff07be0e1c172839507f201cc01d81ab150600fc6eb805100a6017468a946480bb2134517875513ca30542eb86c707b9014e000878d05fe0fe41ca83df0006048427f962b1c3a16b463b865917a101461ef841500a61f9201fc00105fe0fe43ca803e80771e344084023a5623a8c3b58003004600ec02885288077000c000803f008e10a2011c03b000621345168b5d191a008c0288b2300ba2b3454f8af314d635c403f85870c8e19240ca90e305e60bd4441405d8076213451a89f5145a32340118051065a2b340008003073a2bcc58c8a6b0b0e1a645ea85b7026a15141f28b51097a4d42028cea3000259543b5800305fe0f7c1c382e5072a0fe40398811122e2a0c18c84a10a02086c24488471bf2435422b804d9c3a31da011cea300761dac01f8b2300023a8c4268a3713ba241c51a89f52caa1dac2c9800305fe2b3458c8a6b0f161e2434c8051004601b431383cb07b20f9446e88f300ba0134586405d82c2314c02e86770ea60512036cea30ed6186458685d70eaa16947f490c480a31dac00082ff238a009c0388329064a56b484b8227084a39ba026c5d7212e0464191800105fe0c7c43488330aa60974a8984a10a02086c68f8488808f0bfc1ba80311b76211443886b9122e0d4c86183b4807f0004b2a800305fe0f7c1c382e5072a0fe44088917150636ec71a84a10a0208042ed8bd1002e1dd4745823a80773a8c95880218002000c17f80612caa06a408a91c507f2009c1e180710305006617f81a9022a471463483148007000c04e4015967628bc60a83ed07ae28b45ae8a35142e27941b08e7b09be432485a8e712509000e001803f00da038a001c03b008e0064000876b0196008405586ab11562cfc4268a2f182a25f40268019167e00fc00a8af30b0e1e1c3c2876f15c23dcc0019106809b01bc025c2ff0f4e012a010c76b0076008400083ad1086013492692b10e2627ba01fc081008e557c00a8667003202a404a8b3f0bce28bc51a8a2d1472305450b8c8d11a2032c01f864d07da044402885ff159a2a1c54f8af310020f5c69282cb118a236c7b3891b0e6210ec0b2944302563cda028c111157229cc34983d70c6900fe065803f008e557c0108019010202542f38a2f1472234460a8b3f000200ec33380a90ed61e143c38ae1159a2a1c92684ef05961dc415388c5238a048c079891b1ac205946ce403f802a011caaf8019010202542f38a2f145a32345ae8c1513ca00ec37680cb0156029c03a83ed0bfe2c645668a87153e2bcc400863307ae46d402888d91ece00fc39f84ec812b00ec6d480010076210c02683770102006401082ff00b6029c58c841b145e031c4f28bf307964adc8864081810200ec00082ff071a1c1410180472abe005400c80950196029c58c8acd115e2a7c57988011096) (ReplayFast.packedGroup 6 0x2c64362820d049216bc063800306fa214451b8907145e27942c986c5041a02a424585ab00aa17b45354029800a000c1be8029158100e6000800f000a000c21680311d7e2c64014c851145e279460a8dd71d4600041ce864d018e0e64b24801182220f6a007c73f0052007c0148003001e29ac002803906fa2b344268a2f146a28b451c89e5142e3234468801115e616dc5438b1916464ac459882cb1f1e34941738c7320c2236a008c00f0072004416140398052000c0078a6b000200141ce842d00623afc54f884d145a2d74646803915e62cc42db8a8716460ccc0eb841104a100e60078005000600040188ebf109a28bc4f280b10bae2c6459182ef166100a60018a6b000a00a4579884b146a264c01c8ae1150e2c648a08b228073003c00280030052212c51789e5182a00042c9803906fa0b0c3338b1916464ac434c83ed041a193201cc2ff07be00c442394f110d24a3401c4029801e000417f80470586136432783e704aa00e42a983150a6a2d9c045400f801e00a40298003000a2b845438b19164629ac07f8af30c3e54fc57488530d32127424a805900ae28bc51a8a2d22be279446689f5191a1b1c8b2914517aa0f945a84053800201840298001022a000c014800507be43545ab8ebf080221345168a9f150e2c8c5358af316ba075c1284029801e1cfc00f8001022a00a426c83e7012500a60148053800a000c1be884d145e30540078ae1150e2c645918a6b161a2b3432086992c9613bc0c280f0805300041a2873f001e007e0058ae080371e54437400f8002006c0078005003e1fa4001837d109a28b459180290cce323451a89f513262334021c003150e29ac0598af280530014001837d109a28dc4ee83ff0c9a153458c8b0d0d321e24093401f85fe06a408a91c5152a0f0c94688b906460d0c434400f8036000400282ff001e175c4f08e5b005207f484b85a5003e1aec38e825d1c6a0c84596402980020bfc4228fb71d0e5452007c0010032006c002800f07fe0014001839b06fa000417f864d0c4e1dac1e589171c5e2cb494688b8801f1094000801905fe21147db88711d0e544ca98800f01de396c9b88739103223ac2a585f48037000c002800100623afc01783df05fe00a44238e8700864dc4019801b0c9a1dac32f951310d2288c408928d07c21d942a3949a8037000401782ff0062211c743804300664dc400d8619161a22c439c830f0aa2513c3cb816a80870f7c127841904ad006e00082ff1d0e0f7c001811500361b94861824280530014001800100623afc21680290c9a189c3b5804300063afc4268a8700020e743268b190f124dac0848a3713ba241c51a89f500a619dc6b28a6b09ba0aa2029c23f14b900a600083450c32014c014404389a60d72018c3df0d824a341354029800216942d380711cb6007c758825d049e4dc200fc755004e095407d40159d4608d400e84c68017160430f8001073a212c01182651b1228bc1ec83d717e630544be910307ea148c00f88c5133a243427984710ed900160028dd71d460054101800b0052212c0638a2f182a08d4570811100a218c41eb880100622c62005c0051bae3a8c00580150406000c21494c70c9a28bc4f28bf3182a0fb458c8ae102223ddc09f839900633454057862a8053001475180150006000417f8375108a1c8c96580331096031c51783cb182a08d4570861f134a16b470285052d7e59ac4aa400580160054101800300ba212c5178a2d13ca2fcc60a8b5d191a00145358af30a522b842bf86450062187c3188029153e01fc4639169159a4ac406383d711ba2364495905f034a39ec2618b0e8063212c5178c1500d100a6000803106ea18a40458b0d0c761d24814841f03d63822002c00b002a017439f87e915c201bc001884b145e28d44fa897d182a2fcc000839d159a08e430f9103220e2c8c04484ef07ae166c1fa80570a460d5c8c7801f118a001431c8497133a24340148541008501be00a805d15c20004030880116321904078405d80160054001805d0a522b844268a2f182a01bc03a4081800a13d427940758016000c02e8529109a28bc60a801515c2000417f92b1018e0fd41e58629062a2c3412d864f00722234045406f8c3e01a695883f480bb1cfc005801500061fa402e8069298e28bc5f98c1515c2187c2c0910707ea09e40118fd709de148c078918e80d3017400a800105fe0dd44258a2f17e630545708b872205010e27a804280bb1fa4000800b002a080c00182ff022a01844258a2f145a28e44f28bf3182a2d74468805d08522b8458c8b2314d62b343208b0d153e426434c962309de09940b088dd11c20f2c0ef895107861b9c200815a80bb0bfc1ba88450e462b0c1dd8032801700542168ae1001601466eb8ea300020e7442580c7145e279460a82350c6618c4028400b800200bc00a800b15c210b44258a2d191a008c01087490161008e4258a2f182a187c01183f48043000400183df022a1b9486a81ce8017002c751801515c21a0c2168001002a2b84005805d070e0f7c00182ff0042055c4228415019e1f840f3842e804300047518015004202ec0008ae1070e0f7c00182ff0c52045c45896650c9e14d44ed94cd02f2381401996bf09f623f202ecdd71d4600041ce884d0c9a28bc319863113ca30541f6805187b60e6458c4021870e)) (q (ReplayFast.packedGroup 6 0x255200bc0051082000c00082ff0122016c03585f301e6196c13285d10796051c1e1400d8016212c51789e502160004005842d15c2008c01f400b801200140018001073a002c751800d002e006c014842d003a3afc426864d02fa2c645958a2f0c4a188c34d83db13ca30541cc401d90860072014c01b002e00340058ea30012000c000839d06fa2134326817d145e28d451686250c46279450b8c8d006e0f5c46d8a8714d62bcc5958b311a4a161c2db8706803b000c00083df06e609ac20a8c2d251a1b3a00dc009000a000417f80b1057e425a00bc00d00163a8c00280030406005c00d80290852531c3268a2f145a279460a89fd16322cac34d801c8053002c00082ff070e212c3c08a2e8037000c00082ff06ea210c9e893d7031a108498a951301a20c9200bc203001a002c7518009000a000c0008017003610a4a63864d02fa28bc31286190c4627940368b188037210417f83df070e0e541fc80731df20c94a8984a1099a12241158d9f09f22f443f1875508c200b42eb80c2802f0014420800900020bfc1ba92cb0e4600cc4ab80b0801b002c001800105fe005c00d8ebf109a28bc006839b0f01003600580090006005c00d8ebf02fa3a8c326800501620034028401b8002006c0024017800a002c006800907ee3a8c2c980030002006c00b8429298e19340be8a2f0222279456694eb05860f5c2908556802f0bfc1ef8387072a0fe401d8ef90eaa2a0c2d184ff0a6612242d685110081003601a80008017002400286ed0006000417f839d0e7e064c0058029002e00ac75f884d0c9a2a1c58c8a6b15e62cc454f8a2f146a28b431286230b0e305450b88cd16ba3234063872b0b6e00c41ed85bf085a0e6c006403184ea216c138402b80020bfc0c986b30006210c033825d03ea0d34331871d063603aa014c00b00020bfc00281930012000c1018017005221b4a638429145e28d4516864d13ca305450b8b5d191a189431183ed16622b341eb8b1914d62bcc54f85870e5616dc97d40298d660bfc1ef8387072a0fe40b6803b00ce1d5454185a30a02086c3878488802f0024958400b8002001435980090006068400580171d7e21345178c1507da0f2c01482b1016100a6000800305fe0e6c45c928d1576154c3b4850310dd005e00281a100020bfc0c986b30006005c4ed874927c2029412d888d04da1b5a00bc0090161002e35994f103421dac02d8a6722a603cc156865d1872140c7084009801600ac0058ea30012000c000839d002e0df4426864d145e279460a83ed022200a43118031006e0f5c5438b1914d62bcc5958e9b0b0e4814247863f035e457c5b091f4806f29c45608039158900c6018800b0012000c00b837d109a28bc4f285d701b21692018c00b1d460024001801706fa19341ff802980163a8c0048003002e0df44268a2f182a0fb41e5864d000a000417f801b07360c9402a82bf009d006e42188a90a3622fc35a89550179005e0058ea30012001400182030e52006c01480170062212c5178a2d018e279460a89fd16ba32341e5823502de18943118429159a0f5c58c8a6b153e2bcc00e85b70b7d00c639488410bae20844f09515023207a45248ccb046e405440288070d1500a600d800b1d4608ca00dc0050b26002c7518009000600040148667050a212c21480c7145e193400d89e507ae0e4c2908e9a805300140058001006a025a00dc0091599002e39f801b003e002a010c62507b2189a005c00b000a006c4258a2f182a00040048061084a09fc07e401b8002001435987d1260e0024001800b00420e6c00d80030736000417f87610cbe233c0e595130a02471a010c2ff03261acc421806704d225ea005c08d00090026004802b0e7e00244258a2d191a0004570800b068a0082004c00107be10b400282ff073a00a47518031008e00dc42580c7145e279460a80f5046a0444028862307b6099c026805506520c94408928d11620f7c17f89ab02d216f45d78009082e111c24882e8809b3a8c0638001073a212c51789e5182a08d4088862307b609d402692051631014600083df05fe013c02a83290b564a347f485bd0b5a105c051404f8006212c51789e5009a097c52f838f14f500de00288b100623a8c00083df0006175c03184d312ae3afc019884d2c6a28bc51b814f13ca241c84b803700aa298c4978a7e808f00a40238096809b000c5318aeb152e01fc0f24047800a00a40188ea3085a00041ce884b018e28bc4f28c15046a044401a8e310c462a1c58c8b05007305741ed403590820bfca7882bf09321ad44aa8136806300041ef800305fe1ca41fc82e502da00d409e8bd1116201341e1402980020f7c00280030d661f4498383af00623afc4268a2f182a00a43b587951cb621bc0388811079e389c5538e31089215445864029a60e069c32f8bd1102201c425c400f950e2c8c5988a2116550016023800f1bae3a8c002800300020bfc1ce803906fa2c6401488510c9a136c68a8a2f146a188c31283cb07ae06ac4fe89f511ba0ca402a8a87164629ac59581af287a163412391f5009d011e002800f1d46011c001805106fa1934320800f000a3a8c023800300a20df44288a2f1632279432680c71bae199c672808280a3003c023842d00a22b82023c00f1bae3a8c00280030b2600e41be88510c9a031c51789e50052) (ReplayFast.packedGroup 6 0xa60028c7b0e7e00340018015109a28bc2c9800b0fd228b46468a3513ea264c4668c1500022c8c5358acd163e00a4333804300c100a60018a6b109a28e44688a2f17e6001435f8b0d0c82521c0b0864d0a4617248c74015801a002c4268a3911a228dc4838a3513ea28bc4fe8c15000a000c00a8b2314d62cac56686a1163e00a454f898309c200cc01a87c917de38ac29e84c1233e0fba01ac8e516a20c4432684db0c6225ca019c00300020bfc0aa840b0fb200cc21b4029801a21345178c150016001400a8acd000629ac58f8b2b16461a845f98001073a0cb4014861f0b02440c32685792212015cba5837505f62a1c0c5818f277d00ce1e58055135900a642282ff1b76365c357911112aa54c48b887b3005206dc18e845c805315645504015945e30545f9800300020bfc02280150033441c1e58125135900563c886ad1c6a0c52006cae10002001400d8015001a002c3f4884d146a27d44c988cd00062c8c5358a8716562bcc5668bcb003212f41cf81d48033213451a89f5179650f451c88d102c21fe42e48013097a19d41cf88e6802b0034005884d146e27744838a3513ea28bc60a80050006000400c8ae1003600a41cd8025002a00be2eb89e10091009601281c9238d00a6005884d146e241c00280030002082c00d839b14d62a1c5868acd0bc2058400981ab0172015488c401b838e1cbc37583b30f6601c4a944019801a2b8400580050002114c18281710006213451b89070016277451a89f5145e305400acb2314d62a1c5958b0d159a008403b400d800a000463d8015001a00540028c7b00161fa44268a2d191a28d44fa8993119a000456680191646006c33380428037000c5358b0d15e605846b64019822a018441181a9084a215c708842126e1005657080050f2231ec001800100321d340fe907500362c3400a86190796189a00dc5d713c2169c4d981c90091002e4268a2d191a2d7400280011c42006c2c98029001600bc0188b23150e2cac5798a9f1002075c0968086806300041ef80030ebe0312017c0010fd210b400d884d000a3884014800b0b260f7c51a89f5119a000c17f802f16462a1c5958a9f0bc2075ca1e897503561ffc1b183292c5e015403d8c42805f0dcca1381b68053006c00083df085a1fa40028023022a0d1441190d5108d008e4268a2f182a2fcc000839d0c3e160488380a10c9a3f5c78f852326d5006e00280011c421fa44268a2d191a28d44fa8993119a2b8400580230052006c0168043164500b65168c8d0409006e00080051c42006c57080230052002c15d802c8053027c42394f105da0a52011c00500362b843f48151004600a2016ca87161a004c4268a37120e277451a89f5145e305433a8b2300ee2caa014cb0d000a0004710884d085a002c0018a3513ea23345918a871656178454f801303ae50f43fc87ff0cea230c7f840238002388400583df05fe09ac1b980c5108a2a1c0d580551921006e570800500360004710800d003f000401783df000609ac1b9841521aa065c8a5834e803700143c88003000238841ef874d03fa41d400ac5e1035620fc4d9942a801b211c04d400b800629aa004c5810519001604e800b109628bc60a8015046a3dcc00180050016212c5178c15002a002428c83cb001a000400f80d7001610b45708009109628bc00a8c15046a146408889e500020e7400d401f8046000400e884300060bfc05880292296007c05181f7083e0d6200fc5ad29be007a014c2ff18d2028c70240238002000c42080b10c9e14d44ed873d29be3814951801f12aa1adc6f89289056638cc45b401f887a037200ac00b0e7e007c0068003000a002c004801500460e6c01480c70796000417f802d01621d2412d8c690c0e120a016c0010006381415685ad2d7e454c281934b07f900a6006801500060024005837d000a000417f876b00b6454c079802d0c4e0f2c72f8a410115008e000886d0009005e50d895b0e91005600a80050016212c5168c8d145e305400e801715c1007600083df0006210c1b987de802b00142868000801b002c4258a2f13fa30544f28a2d040600340148235003a005430f8222803b000c002800b109628bc60a80090052146411a8111003a003421e8023145a2c647518429040628dc4838c8d16ba28d450b89e50c82199c04186311eee1a7c2cc8a6b15e62cc454f8acd22c61cac1eb92fa8053002c39f801f0002001401486b300120bfc01880c70796022c72f93e101621d2412d8c690c0e1da2018c001000a00a400e80030012002c4258a2f182a003421e802308520bfc3b5805b22a600b431383cb1cbe022a016c74900d500a635982ff037207a440a40238006000417f837510864f449eb818d2296108498a951d004614641e589ab0655008e0f780011086000c1ba93d127ae1084965803322961acc02f93e11f2217bc80b8549258a0ae43458766803b003400480050016212c51789e5145a323460a8001073a10b45708e770046005c28c82350222006e31883db04ea00f200bc001000600bc533876b07ea18a415687490ffa18ecaf1860f136a2972006c2030016212c5178c15001a08d458c8f730016212c5178c15046a002428c8ea313ca1904333808501050036006800900161cfc00f80050d66000417f8017018e0f2c18a87dd03da096c4468c691232))) (q (q (ReplayFast.packedGroup 5 0x2cc416385670cce390c1c98d768013000c4268a37120e00140038a2d191a28bc4be8c1517e600041ce873f019a29ac579800d0b0e0024566802100162b8430f91070d06440c7eb83d7015a015c46c83571216266418b808080170334579800314d61aac00082ff0056005c54f8a8700265e0c03f80b5161a01544d6804b0f364712004c00d000a001c066800314d600044268a2d191a2d745178c15073a10b400e802d00162c3459882e7001e2b84883868300124daa007c0cd15e6000c5358001003a2a7c03f85872d92002c17f8099150e003c200904104a22e0c0e981a5215d00360028007019a2bcc0018a6b109a28dc4838a3911a228b46468a2f182a00040068015003236a456682c316622b844008a9f2d9213ac019866709de17fc03f88d922d2041200cc0010d56000c17f802b29e2005c1cd802500320fa403889ac80331aac84a855d004e1c0c33f4017816e1dac45540158d561c8463d879100c2109413d400f87be1aac17f8e2700ce003c75e9094801f0bfc1ef83c116ae040c71380990d56041c3b084a501de4f82006c001000a299c3cd9095001a03b41e6400b85fe026435580650e421e443e881fb1e0e299c3b087191cc22d241394007800e002c4268a3513ea285c51789fd182a00041ce8b23249a2cac59890770c9a0fb45b285d90aaa09c4b1e4007800e001400082ff001e211c63f400f801602c4003884d145e30545f980050006000417f800f002a005c00c8ae0802f002c00a843d016200140018001023a175c01781c707ce1e74799883f0c1650aa00ac00b1662000400280070162003c1738a9f1646213451a88cd145e30545f9839d085a3884543811d03ae2b8430881dc801f1ab417f866109b20f9c12a8abb220900368e282ff002d001e006800b06920034005884d145a323451a89f5000a000c000800f05862b345918a6b15e62cc400a858717aa16dc275802105ce236446d88dd11ca31cc0ec8b5f000e01e46be40179ac20f040769646802b1dc48e28016801f0004710801e801b002c4268a35142e28bc60a8005008a00342c98015159a4934007803907d90056001800107be38841b991db018a509c1a0400d800a0114005884d146a27d450b8a2f13fa30540018001073a2b84591924d01622cac59890770c9a17641058b6505ce09c4312906c8017213451c88d1146e241c0028003001600342c98015005200dc5918a6b16562bcc4008acd153e00cc0434037805200340018015109a28bc0058a3911a228b46468a3513ea30540028b2314d62cac5798acd163e2f2c01d8037006900eea1e8977150e00e61e59554806f000c535807d1e15) (ReplayFast.packedGroup 4 0x21345178c15085a003c00a801716564804570401780462b6a00ac00f085a002c3f4802315c1003e003800105fe001404c842d00160024001884d146a23345178c15073a29ac5958a87001e2cc4008c2e71c8635dc1638010801f000417f809907be1c8481982c5004e01c419480bf078a1b842d5400b8012000c4268a37120e00140038a3911a228b46468a35142e28bc60a800105fe2e340058a6b16562bcc566800f15c2200427780151662493472188610e560f2c01a81550262458c21d8055059626b4b508a86802b002c566884d145e30540078ae109de001c002800105fe2e344008af300122cac0018a6b146e241c3558a3911a228b46468b5d13fa1c846d48585153e00ccb64807f21c245a4477864b208610244e689cb105a069491b831108ee0a8c1f7400f80162b340048b2b000629ac4268005000e28bc60a80010b2626e400680b11662023c33384eb1c8635dc1188392801b000c00082ff0e42006c81982c50736471401380710649002e003800500020bfc5c680090006213451a88cd145e30545f9839d085a02645358b2b15e62a1c0058ae10c8a00345988e430bfe0b1c1ed400d95c2000417f8b8d15e61aac390858501b62c32005c00700020bfc0028099150e0024595800314d6213451a88cd145e30542c980c90162)) (q (ReplayFast.packedGroup 3 0xc000837d0852071cb509555238e40641e584a71c8a031a004c00106b6000c17f83df1c4231e41928ebf203210546dd90d50d82007c8a5962d02fd001e4268a2f182a0024005800d000e2cac57092011661001e006800b109a00140038a2f17e62b8430f864d1fae1dac122400d801e002c0048003109a00140038a35119a1afc006808f002200845358a8716620b2c64582e709d6004c109818711ba24ac0da4011909a28d44668a2f182a000c000839d158a29545388011158d0036355800300020bfc390801b2066003416291c5004e210c0388329035629ac54393bf039a4c3438d8baf1bf20392007c00b0012) (ReplayFast.packedGroup 1 0x10c602740048007000a000c2948003000238840188ebe8013001c00280030002002c710800913723afa005c35b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h44 h52 h58 h59 h63 h64 h90 h100 h105 h110 h122 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u36 := (R (R (R Z4112 u63 63) u100 100) u127 127)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2891,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z950 u67 67),Z3810,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1534,Z2300⟩,⟨⟨Z486,Z3166,Z486,Z486⟩,⟨(R u70 Z1091 70),Z4044,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1676 65),Z2470⟩,⟨⟨(R u6 Z638 6),Z3433,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4140,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1884,Z2624⟩,⟨⟨(R Z789 u72 72),Z3629,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1409,(R u57 Z2070 57),Z2765⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2910,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,Z3835,Z984,Z984⟩,Z1572,Z2336⟩,⟨⟨(R Z521 u67 67),Z3302,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u7 Z1127 7),Z4077,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1724,(R u57 Z2499 57)⟩,⟨⟨(R Z682 u110 110),Z3479,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨(R u90 Z1312 90),Z4156,(R u90 Z1312 90),(R u90 Z1312 90)⟩,(R u6 Z1923 6),Z2674⟩,⟨⟨(R u65 Z832 65),Z3690,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1433,(R (R Z2143 u44 44) u58 58),Z2788⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u121 Z3039 121),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1013,Z3874,Z1013,Z1013⟩,Z1615,Z2386⟩,⟨⟨Z565,Z3319,Z565,Z565⟩,⟨Z1170,Z4095,Z1170,Z1170⟩,Z1758,Z2547⟩,⟨⟨(R u71 Z723 71),Z3515,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1350,(R u7 Z1976 7),Z2703⟩,⟨⟨(R u90 Z880 90),Z3733,(R u90 Z880 90),(R u90 Z880 90)⟩,(R Z1476 u125 125),Z2203,Z2809⟩⟩,⟨⟨⟨(R u90 Z450 90),Z3095,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R Z1053 u69 69),Z4026,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1634,(R Z2432 u127 127)⟩,⟨⟨(R Z602 u5 5),Z3378,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1202,(R (R Z4122 u63 63) u127 127),Z1202,Z1202⟩,(R (R (R u36 Z1820 36) u44 44) u52 52),Z2586⟩,⟨⟨Z758,Z3582,Z758,Z758⟩,Z1382,(R u36 Z2017 36),(R Z2747 u125 125)⟩,⟨⟨(R Z921 u3 3),Z3764,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1509,Z2259,(R Z2854 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2896,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z957,Z3820,Z957,Z957⟩,Z1539,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨(R Z496 u3 3),(R (R Z3180 u58 58) u64 64),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u70 Z1099 70),Z4063,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1687 u105 105),Z2480⟩,⟨⟨(R u6 Z647 6),Z3439,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u121 Z1258 121),Z4144,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1892,Z2628⟩,⟨⟨(R u1 Z798 1),Z3642,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u90 Z1413 90),(R u57 Z2078 57),Z2770⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u57 Z2925 57),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z989,Z3841,Z989,Z989⟩,(R Z1585 u127 127),Z2341⟩,⟨⟨Z527,Z3306,Z527,Z527⟩,⟨(R u71 Z1142 71),Z4082,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1741 u66 66) u100 100),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z694 7),Z3489,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R u90 Z1320 90) u122 122),Z4160,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,(R u70 Z1938 70),Z2680⟩,⟨⟨Z840,Z3707,Z840,Z840⟩,Z1450,(R (R Z2167 u105 105) u122 122),Z2793⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3052,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1027 u5 5),Z3878,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1620,Z2395⟩,⟨⟨Z572,Z3331,Z572,Z572⟩,⟨Z1178,Z4099,Z1178,Z1178⟩,Z1783,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 Z730 71),Z3524,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1358,(R u71 Z1991 71),Z2721⟩,⟨⟨(R u90 Z889 90),Z3749,(R u90 Z889 90),(R u90 Z889 90)⟩,(R Z1480 u125 125),Z2214,Z2818⟩⟩,⟨⟨⟨(R u90 Z457 90),(R Z3099 u122 122),(R u90 Z457 90),(R u90 Z457 90)⟩,⟨(R u6 Z1060 6),Z4030,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1638,Z2437⟩,⟨⟨Z612,Z3385,Z612,Z612⟩,⟨(R Z1212 u72 72),Z4126,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1852,(R Z2592 u122 122)⟩,⟨⟨Z766,Z3596,Z766,Z766⟩,Z1392,Z2025,(R Z2752 u125 125)⟩,⟨⟨Z928,Z3780,Z928,Z928⟩,(R u90 Z1513 90),Z2268,Z2859⟩⟩⟩,⟨⟨⟨⟨Z141,Z2901,Z141,Z141⟩,⟨(R Z975 u52 52),Z3826,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1558 u63 63),(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z504,(R (R Z3184 u58 58) u64 64),Z504,Z504⟩,⟨Z1105,Z4069,Z1105,Z1105⟩,Z1698,(R Z2485 u110 110)⟩,⟨⟨(R u6 Z653 6),Z3462,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u90 Z1297 90),Z4148,(R u90 Z1297 90),(R u90 Z1297 90)⟩,(R Z1902 u69 69),Z2638⟩,⟨⟨(R u1 Z808 1),Z3654,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u90 Z1417 90),Z2086,Z2780⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z995,Z3860,Z995,Z995⟩,Z1598,Z2346⟩,⟨⟨Z538,Z3310,Z538,Z538⟩,⟨(R u71 Z1150 71),Z4086,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1745 u66 66) u100 100),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z703 7),Z3498,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1336,(R (R Z4164 u63 63) u127 127),Z1336,Z1336⟩,(R u70 Z1950 70),Z2688⟩,⟨⟨Z858,Z3713,Z858,Z858⟩,Z1454,Z2185,Z2800⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1035,Z4017,Z1035,Z1035⟩,Z1625,Z2410⟩,⟨⟨Z578,Z3339,Z578,Z578⟩,⟨(R Z1187 u8 8),Z4114,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R (R Z1794 u67 67) u100 100),Z2570⟩,⟨⟨Z742,Z3550,Z742,Z742⟩,Z1370,(R u71 Z1999 71),Z2729⟩,⟨⟨Z902,Z3756,Z902,Z902⟩,Z1485,(R Z2219 u105 105),Z2833⟩⟩,⟨⟨⟨(R u90 Z466 90),(R Z3104 u122 122),(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R u6 Z1071 6),Z4035,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1647 1),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z619,Z3412,Z619,Z619⟩,⟨(R u57 Z1229 57),Z4130,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1869,Z2610⟩,⟨⟨Z772,Z3614,Z772,Z772⟩,(R Z1396 u26 26),Z2040,Z2756⟩,⟨⟨Z935,Z3786,Z935,Z935⟩,(R u90 Z1518 90),(R Z2274 u100 100),(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z2906,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z979,Z3830,Z979,Z979⟩,Z1563,Z2332⟩,⟨⟨Z512,(R (R (R Z3207 u110 110) u122 122) u125 125),Z512,Z512⟩,⟨(R u7 Z1118 7),Z4073,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u36 Z1705 36),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z667 70),Z3471,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u90 Z1303 90),(R (R Z4152 u63 63) u127 127),(R u90 Z1303 90),(R u90 Z1303 90)⟩,(R u6 Z1915 6),Z2643⟩,⟨⟨(R u65 Z824 65),Z3661,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1421,Z2135,Z2784⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1001,Z3864,Z1001,Z1001⟩,(R Z1611 u64 64),Z2354⟩,⟨⟨(R Z553 u44 44),(R Z3314 u127 127),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1156 71),Z4091,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u36 Z1751 36),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z714 71),Z3509,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1345 u59 59),(R u7 Z1967 7),(R Z2697 u100 100)⟩,⟨⟨(R u90 Z873 90),Z3719,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1462,(R (R Z2194 u44 44) u59 59),Z2804⟩⟩,⟨⟨⟨Z434,Z3085,Z434,Z434⟩,⟨Z1043,Z4022,Z1043,Z1043⟩,Z1630,Z2419⟩,⟨⟨Z590,Z3372,Z590,Z590⟩,⟨Z1194,Z4118,Z1194,Z1194⟩,(R u36 Z1800 36),Z2577⟩,⟨⟨Z749,Z3575,Z749,Z749⟩,Z1374,(R u71 Z2004 71),Z2736⟩,⟨⟨Z911,Z3760,Z911,Z911⟩,Z1497,Z2252,Z2839⟩⟩,⟨⟨⟨Z478,(R u57 Z3122 57),Z478,Z478⟩,⟨(R u6 Z1077 6),Z4040,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1655 1),Z2466⟩,⟨⟨(R Z628 u69 69),Z3424,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1235 57),Z4135,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1879,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z781,Z3618,Z781,Z781⟩,(R u90 Z1405 90),(R (R Z2060 u72 72) u100 100),Z2760⟩,⟨⟨(R Z945 u67 67),Z3792,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1523,Z2281,(R (R Z2885 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2892,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z951,Z3816,Z951,Z951⟩,Z1535,Z2301⟩,⟨⟨Z490,Z3167,Z490,Z490⟩,⟨(R u70 Z1093 70),Z4045,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1679 65),Z2471⟩,⟨⟨(R u6 Z641 6),Z3434,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4141,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1886,Z2625⟩,⟨⟨(R Z790 u72 72),Z3632,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1410,(R u57 Z2072 57),Z2766⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2911,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z3837,Z986,Z986⟩,(R Z1582 u127 127),Z2337⟩,⟨⟨(R Z522 u67 67),Z3303,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u7 Z1129 7),Z4079,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1725,(R u57 Z2502 57)⟩,⟨⟨Z686,Z3483,Z686,Z686⟩,⟨(R (R u90 Z1317 90) u122 122),(R (R Z4157 u63 63) u127 127),(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,(R u6 Z1924 6),Z2675⟩,⟨⟨(R u65 Z834 65),Z3696,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1434,Z2158,Z2790⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u121 Z3040 121),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1019,Z3875,Z1019,Z1019⟩,Z1616,Z2387⟩,⟨⟨Z566,Z3320,Z566,Z566⟩,⟨Z1172,Z4096,Z1172,Z1172⟩,Z1760,Z2560⟩,⟨⟨(R u71 Z726 71),Z3517,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1355,(R u7 Z1977 7),Z2704⟩,⟨⟨(R u90 Z882 90),Z3735,(R u90 Z882 90),(R u90 Z882 90)⟩,(R Z1477 u125 125),Z2204,Z2810⟩⟩,⟨⟨⟨Z451,Z3096,Z451,Z451⟩,⟨(R Z1054 u69 69),Z4027,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1635,(R Z2433 u127 127)⟩,⟨⟨Z607,Z3380,Z607,Z607⟩,⟨Z1204,Z4123,Z1204,Z1204⟩,(R (R (R u36 Z1823 36) u44 44) u52 52),(R Z2588 u122 122)⟩,⟨⟨(R Z760 u8 8),Z3589,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1383,Z2019,(R Z2748 u125 125)⟩,⟨⟨(R Z924 u3 3),Z3775,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1510,Z2261,(R Z2856 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2897,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,Z3823,Z962,Z962⟩,Z1540,(R (R Z2324 u105 105) u110 110)⟩,⟨⟨(R Z500 u3 3),(R (R Z3181 u58 58) u64 64),(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u70 Z1100 70),Z4064,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1693,(R Z2482 u110 110)⟩,⟨⟨(R u6 Z648 6),Z3441,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u121 Z1260 121),Z4145,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1895,Z2629⟩,⟨⟨(R u1 Z800 1),Z3645,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u90 Z1414 90),(R u57 Z2080 57),Z2771⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u57 Z2926 57),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z990,Z3854,Z990,Z990⟩,(R Z1586 u127 127),Z2342⟩,⟨⟨Z528,Z3307,Z528,Z528⟩,⟨(R u71 Z1144 71),Z4083,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1742 u66 66) u100 100),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z695 7),Z3491,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R u90 Z1321 90) u122 122),(R (R Z4161 u63 63) u127 127),(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u70 Z1941 70),Z2682⟩,⟨⟨Z845,Z3708,Z845,Z845⟩,Z1451,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2794⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1031,Z3879,Z1031,Z1031⟩,Z1621,(R Z2406 u63 63)⟩,⟨⟨Z574,Z3333,Z574,Z574⟩,⟨Z1181,Z4100,Z1181,Z1181⟩,Z1784,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z732 71),Z3531,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1365,(R u71 Z1993 71),Z2722⟩,⟨⟨(R Z894 u66 66),Z3750,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1481,Z2215,Z2819⟩⟩,⟨⟨⟨(R u90 Z459 90),(R Z3100 u122 122),(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u6 Z1063 6),(R (R Z4031 u63 63) u127 127),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1639,Z2439⟩,⟨⟨Z613,Z3386,Z613,Z613⟩,⟨(R Z1213 u72 72),Z4127,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1860,(R Z2593 u122 122)⟩,⟨⟨Z768,Z3602,Z768,Z768⟩,Z1393,(R u36 Z2028 36),Z2753⟩,⟨⟨Z929,Z3782,Z929,Z929⟩,(R u90 Z1514 90),(R Z2270 u100 100),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z2902,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z976 u52 52),Z3827,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1560 u63 63),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z506,Z3199,Z506,Z506⟩,⟨Z1110,Z4070,Z1110,Z1110⟩,Z1699,Z2486⟩,⟨⟨Z656,Z3467,Z656,Z656⟩,⟨(R u90 Z1298 90),Z4149,(R u90 Z1298 90),(R u90 Z1298 90)⟩,Z1905,Z2639⟩,⟨⟨(R u1 Z811 1),Z3656,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1418,Z2117,Z2781⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u121 Z2936 121),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z998,Z3861,Z998,Z998⟩,Z1601,Z2348⟩,⟨⟨(R Z550 u44 44),(R Z3311 u127 127),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1152 71),Z4087,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1746,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z704 7),Z3500,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1339,Z4165,Z1339,Z1339⟩,(R Z1952 u110 110),Z2691⟩,⟨⟨(R (R Z866 u2 2) u26 26),Z3715,(R (R Z866 u2 2) u26 26),(R (R Z866 u2 2) u26 26)⟩,Z1456,Z2188,Z2801⟩⟩,⟨⟨⟨(R Z417 u105 105),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1037,Z4018,Z1037,Z1037⟩,Z1626,Z2412⟩,⟨⟨Z579,Z3341,Z579,Z579⟩,⟨Z1190,Z4115,Z1190,Z1190⟩,(R (R Z1795 u67 67) u100 100),Z2571⟩,⟨⟨Z743,Z3557,Z743,Z743⟩,Z1371,(R u71 Z2000 71),Z2730⟩,⟨⟨Z903,Z3757,Z903,Z903⟩,Z1490,(R Z2220 u105 105),Z2835⟩⟩,⟨⟨⟨(R Z469 u66 66),(R u57 Z3110 57),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u6 Z1073 6),Z4037,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1649 1),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z622,Z3415,Z622,Z622⟩,⟨(R u57 Z1231 57),(R (R Z4131 u63 63) u127 127),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1874 u5 5),Z2613⟩,⟨⟨Z775,Z3615,Z775,Z775⟩,(R u90 Z1402 90),Z2045,Z2757⟩,⟨⟨Z937,Z3787,Z937,Z937⟩,(R u90 Z1519 90),(R Z2275 u100 100),(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2907,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,Z3831,Z980,Z980⟩,Z1565,Z2333⟩,⟨⟨Z513,(R (R (R Z3209 u110 110) u122 122) u125 125),Z513,Z513⟩,⟨(R u7 Z1120 7),Z4074,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u36 Z1707 36),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z670 70),Z3472,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u90 Z1306 90),Z4153,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R u6 Z1918 6),Z2644⟩,⟨⟨(R u65 Z826 65),Z3665,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1426,(R (R Z2138 u44 44) u58 58),Z2785⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u121 Z3027 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1002,Z3866,Z1002,Z1002⟩,(R Z1612 u64 64),Z2382⟩,⟨⟨Z555,(R Z3315 u127 127),Z555,Z555⟩,⟨Z1158,Z4092,Z1158,Z1158⟩,(R u36 Z1752 36),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z717 71),Z3510,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1346 u59 59),(R u7 Z1968 7),(R Z2698 u100 100)⟩,⟨⟨Z875,Z3721,Z875,Z875⟩,Z1466,(R (R Z2195 u44 44) u59 59),Z2805⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z3086,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,⟨Z1045,Z4023,Z1045,Z1045⟩,Z1631,Z2421⟩,⟨⟨Z596,Z3373,Z596,Z596⟩,⟨Z1196,Z4119,Z1196,Z1196⟩,(R u36 Z1803 36),Z2579⟩,⟨⟨Z751,Z3577,Z751,Z751⟩,Z1375,Z2005,Z2738⟩,⟨⟨Z913,Z3761,Z913,Z913⟩,(R Z1502 u26 26),Z2253,Z2844⟩⟩,⟨⟨⟨Z480,(R u57 Z3123 57),Z480,Z480⟩,⟨Z1079,Z4041,Z1079,Z1079⟩,Z1661,Z2467⟩,⟨⟨(R Z630 u69 69),Z3425,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1237 u26 26),Z4137,(R Z1237 u26 26),(R Z1237 u26 26)⟩,Z1880,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z784,Z3619,Z784,Z784⟩,Z1406,(R (R Z2062 u72 72) u100 100),Z2761⟩,⟨⟨(R Z947 u67 67),Z3801,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u90 Z1525 90),Z2283,Z2887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2894,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z952,Z3817,Z952,Z952⟩,Z1536,Z2302⟩,⟨⟨Z493,Z3178,Z493,Z493⟩,⟨(R u70 Z1095 70),Z4046,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1682 65),Z2478⟩,⟨⟨(R u6 Z642 6),Z3436,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u121 Z1255 121),Z4142,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1889,Z2626⟩,⟨⟨Z792,Z3633,Z792,Z792⟩,Z1411,(R u57 Z2074 57),Z2767⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2923 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z987,Z3839,Z987,Z987⟩,(R Z1583 u127 127),Z2339⟩,⟨⟨(R Z525 u67 67),Z3304,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u7 Z1130 7),Z4080,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1727,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z688 7),Z3486,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R u90 Z1318 90) u122 122),Z4158,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,(R u6 Z1925 6),Z2677⟩,⟨⟨(R u65 Z835 65),Z3697,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1442,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2791⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u121 Z3041 121),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1022,Z3876,Z1022,Z1022⟩,Z1617,Z2389⟩,⟨⟨Z568,Z3321,Z568,Z568⟩,⟨Z1174,Z4097,Z1174,Z1174⟩,Z1763,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z727 71),Z3521,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1356,(R u7 Z1978 7),Z2706⟩,⟨⟨Z884,Z3742,Z884,Z884⟩,(R Z1478 u125 125),Z2205,Z2812⟩⟩,⟨⟨⟨(R u90 Z453 90),Z3097,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R Z1055 u69 69),Z4028,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1636,(R Z2434 u127 127)⟩,⟨⟨Z609,Z3382,Z609,Z609⟩,⟨Z1207,Z4124,Z1207,Z1207⟩,(R (R (R u36 Z1824 36) u44 44) u52 52),(R Z2589 u122 122)⟩,⟨⟨(R Z761 u8 8),Z3591,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1384,(R u36 Z2022 36),(R Z2750 u125 125)⟩,⟨⟨Z925,Z3776,Z925,Z925⟩,Z1511,Z2262,(R Z2857 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2899,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z963,Z3824,Z963,Z963⟩,Z1545,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z501,(R Z3182 u64 64),Z501,Z501⟩,⟨(R u70 Z1102 70),Z4066,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u36 Z1695 36),(R Z2483 u110 110)⟩,⟨⟨(R u6 Z650 6),Z3446,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u121 Z1261 121),(R (R Z4146 u63 63) u127 127),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1900 u69 69),Z2630⟩,⟨⟨(R u1 Z804 1),Z3652,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u90 Z1415 90),(R u57 Z2081 57),Z2776⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z2927 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z992,Z3858,Z992,Z992⟩,Z1587,Z2343⟩,⟨⟨Z529,Z3308,Z529,Z529⟩,⟨(R u71 Z1146 71),Z4084,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1743 u66 66) u100 100),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z697 7),Z3495,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1322,Z4162,Z1322,Z1322⟩,(R u70 Z1944 70),Z2684⟩,⟨⟨Z846,Z3710,Z846,Z846⟩,Z1452,(R (R Z2169 u110 110) u122 122),Z2796⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1032,Z3881,Z1032,Z1032⟩,Z1622,(R Z2408 u63 63)⟩,⟨⟨Z576,Z3335,Z576,Z576⟩,⟨(R Z1184 u8 8),(R (R Z4101 u63 63) u127 127),(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1786,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z735,Z3545,Z735,Z735⟩,Z1366,(R u71 Z1994 71),Z2725⟩,⟨⟨Z898,Z3753,Z898,Z898⟩,Z1483,(R Z2217 u105 105),(R Z2830 u63 63)⟩⟩,⟨⟨⟨Z460,(R Z3101 u122 122),Z460,Z460⟩,⟨(R u6 Z1067 6),Z4033,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1640,Z2444⟩,⟨⟨Z616,Z3388,Z616,Z616⟩,⟨(R Z1215 u72 72),Z4128,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1863,Z2594⟩,⟨⟨Z769,Z3610,Z769,Z769⟩,Z1394,(R Z2035 u8 8),Z2754⟩,⟨⟨Z931,Z3783,Z931,Z931⟩,Z1516,(R Z2271 u100 100),Z2863⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2903,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z977 u52 52),Z3828,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1561,Z2330⟩,⟨⟨Z507,(R (R (R Z3205 u110 110) u122 122) u125 125),Z507,Z507⟩,⟨(R u7 Z1113 7),Z4071,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1701,(R Z2487 u110 110)⟩,⟨⟨(R u70 Z661 70),Z3469,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u90 Z1300 90),Z4150,(R u90 Z1300 90),(R u90 Z1300 90)⟩,(R u6 Z1909 6),Z2641⟩,⟨⟨Z814,Z3658,Z814,Z814⟩,Z1419,Z2122,Z2782⟩⟩,⟨⟨⟨Z368,(R u121 Z2938 121),Z368,Z368⟩,⟨Z999,Z3862,Z999,Z999⟩,(R Z1609 u64 64),Z2351⟩,⟨⟨(R Z551 u44 44),(R Z3312 u127 127),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1153 71),Z4088,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u36 Z1748 36),(R u121 Z2528 121)⟩,⟨⟨(R u7 Z706 7),Z3501,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1343,(R (R Z4166 u63 63) u127 127),Z1343,Z1343⟩,Z1958,(R Z2694 u100 100)⟩,⟨⟨(R (R Z870 u2 2) u26 26),Z3716,(R (R Z870 u2 2) u26 26),(R (R Z870 u2 2) u26 26)⟩,Z1457,(R (R Z2191 u44 44) u59 59),Z2802⟩⟩,⟨⟨⟨Z421,Z3083,Z421,Z421⟩,⟨Z1039,Z4019,Z1039,Z1039⟩,Z1628,Z2413⟩,⟨⟨Z580,Z3351,Z580,Z580⟩,⟨Z1191,Z4116,Z1191,Z1191⟩,(R (R Z1796 u67 67) u100 100),Z2573⟩,⟨⟨Z745,Z3572,Z745,Z745⟩,Z1372,(R u71 Z2002 71),Z2732⟩,⟨⟨Z905,Z3758,Z905,Z905⟩,Z1491,(R Z2222 u105 105),Z2836⟩⟩,⟨⟨⟨Z474,(R u57 Z3111 57),Z474,Z474⟩,⟨(R u6 Z1074 6),Z4038,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1650 1),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z625,Z3417,Z625,Z625⟩,⟨(R u57 Z1232 57),Z4132,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1875 u5 5),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z777,Z3616,Z777,Z777⟩,(R u90 Z1403 90),Z2051,Z2758⟩,⟨⟨Z939,Z3789,Z939,Z939⟩,(R u90 Z1520 90),Z2276,(R Z2882 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2908,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,Z3832,Z981,Z981⟩,Z1566,Z2334⟩,⟨⟨Z516,(R (R Z3210 u110 110) u122 122),Z516,Z516⟩,⟨(R u7 Z1122 7),Z4075,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1710,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z673 70),Z3475,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u90 Z1307 90),Z4154,(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R u6 Z1920 6),Z2645⟩,⟨⟨(R u65 Z828 65),Z3670,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1428,(R (R Z2140 u44 44) u58 58),Z2786⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u121 Z3028 121),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1003,Z3868,Z1003,Z1003⟩,(R Z1613 u64 64),Z2383⟩,⟨⟨Z557,Z3317,Z557,Z557⟩,⟨Z1163,Z4093,Z1163,Z1163⟩,(R u36 Z1754 36),Z2537⟩,⟨⟨(R u71 Z720 71),Z3512,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1347 u59 59),(R u7 Z1971 7),(R Z2699 u100 100)⟩,⟨⟨(R u90 Z876 90),Z3722,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1468,Z2201,Z2806⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z3087,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,⟨Z1048,Z4024,Z1048,Z1048⟩,Z1632,(R Z2429 u127 127)⟩,⟨⟨Z599,Z3375,Z599,Z599⟩,⟨Z1198,Z4120,Z1198,Z1198⟩,(R u36 Z1806 36),Z2580⟩,⟨⟨Z752,Z3578,Z752,Z752⟩,Z1380,Z2011,Z2742⟩,⟨⟨Z916,Z3762,Z916,Z916⟩,(R Z1506 u26 26),Z2255,Z2845⟩⟩,⟨⟨⟨Z481,(R u57 Z3124 57),Z481,Z481⟩,⟨(R u70 Z1086 70),Z4042,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1670 65),Z2468⟩,⟨⟨(R Z632 u69 69),Z3427,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4138,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1881,(R Z2620 u59 59)⟩,⟨⟨(R Z786 u72 72),Z3620,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1407,(R (R Z2063 u72 72) u100 100),Z2762⟩,⟨⟨(R Z948 u67 67),Z3803,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u90 Z1526 90),Z2297,Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2895,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z954,Z3818,Z954,Z954⟩,Z1537,Z2317⟩,⟨⟨(R Z495 u3 3),(R (R Z3179 u58 58) u64 64),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u70 Z1097 70),(R (R Z4047 u63 63) u127 127),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1685 65),Z2479⟩,⟨⟨(R u6 Z644 6),Z3437,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u121 Z1257 121),Z4143,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1890,Z2627⟩,⟨⟨(R u1 Z795 1),Z3635,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u90 Z1412 90),(R u57 Z2076 57),Z2768⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 Z2924 57),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z988,Z3840,Z988,Z988⟩,(R Z1584 u127 127),Z2340⟩,⟨⟨(R Z526 u67 67),Z3305,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1139 71),Z4081,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1736,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z691 7),Z3488,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R u90 Z1319 90) u122 122),Z4159,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,(R u70 Z1935 70),Z2678⟩,⟨⟨(R u65 Z837 65),Z3703,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1449,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2792⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z3050 u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1025 u5 5),Z3877,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1618,Z2393⟩,⟨⟨Z569,Z3328,Z569,Z569⟩,⟨Z1176,Z4098,Z1176,Z1176⟩,(R Z1772 u3 3),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z729 71),Z3522,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1357,(R u71 Z1988 71),Z2707⟩,⟨⟨(R u90 Z886 90),Z3746,(R u90 Z886 90),(R u90 Z886 90)⟩,(R Z1479 u125 125),Z2213,Z2813⟩⟩,⟨⟨⟨Z454,Z3098,Z454,Z454⟩,⟨Z1057,Z4029,Z1057,Z1057⟩,Z1637,Z2435⟩,⟨⟨Z610,Z3384,Z610,Z610⟩,⟨(R Z1210 u72 72),Z4125,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R (R (R u36 Z1825 36) u44 44) u52 52),(R Z2591 u122 122)⟩,⟨⟨(R Z763 u8 8),Z3593,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1385,(R u36 Z2023 36),(R Z2751 u125 125)⟩,⟨⟨Z926,Z3778,Z926,Z926⟩,(R u90 Z1512 90),Z2265,(R Z2858 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2900,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z973 u52 52),Z3825,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1546,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z503,(R Z3183 u58 58),Z503,Z503⟩,⟨(R u70 Z1103 70),Z4067,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u36 Z1696 36),(R Z2484 u110 110)⟩,⟨⟨(R u6 Z651 6),Z3454,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u90 Z1296 90),Z4147,(R u90 Z1296 90),(R u90 Z1296 90)⟩,(R Z1901 u69 69),Z2637⟩,⟨⟨(R u1 Z806 1),Z3653,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u90 Z1416 90),(R u57 Z2083 57),Z2777⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z2928 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z993,Z3859,Z993,Z993⟩,Z1595,Z2345⟩,⟨⟨Z535,Z3309,Z535,Z535⟩,⟨(R u71 Z1148 71),Z4085,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1744 u66 66),(R u121 Z2522 121)⟩,⟨⟨(R u7 Z701 7),Z3496,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1330,Z4163,Z1330,Z1330⟩,(R u70 Z1947 70),Z2686⟩,⟨⟨Z849,Z3712,Z849,Z849⟩,Z1453,Z2170,Z2797⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1034,Z4015,Z1034,Z1034⟩,Z1623,Z2409⟩,⟨⟨Z577,Z3337,Z577,Z577⟩,⟨(R Z1186 u8 8),Z4113,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1789,Z2568⟩,⟨⟨Z739,Z3546,Z739,Z739⟩,Z1369,(R u71 Z1997 71),Z2726⟩,⟨⟨Z900,Z3754,Z900,Z900⟩,Z1484,(R Z2218 u105 105),(R Z2832 u63 63)⟩⟩,⟨⟨⟨(R u90 Z463 90),(R Z3102 u122 122),(R u90 Z463 90),(R u90 Z463 90)⟩,⟨(R u6 Z1069 6),Z4034,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),Z2450⟩,⟨⟨Z618,Z3390,Z618,Z618⟩,⟨Z1216,Z4129,Z1216,Z1216⟩,Z1866,Z2606⟩,⟨⟨Z771,Z3613,Z771,Z771⟩,Z1395,Z2039,Z2755⟩,⟨⟨Z933,Z3784,Z933,Z933⟩,Z1517,(R Z2273 u100 100),Z2875⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z2905,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z978,Z3829,Z978,Z978⟩,Z1562,Z2331⟩,⟨⟨Z510,(R (R Z3206 u122 122) u125 125),Z510,Z510⟩,⟨(R u7 Z1116 7),Z4072,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u36 Z1704 36),Z2488⟩,⟨⟨(R u70 Z664 70),Z3470,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u90 Z1301 90),Z4151,(R u90 Z1301 90),(R u90 Z1301 90)⟩,(R u6 Z1914 6),Z2642⟩,⟨⟨(R u65 Z821 65),Z3660,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1420,Z2126,Z2783⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u121 Z2943 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1000,Z3863,Z1000,Z1000⟩,(R Z1610 u64 64),Z2353⟩,⟨⟨(R Z552 u44 44),(R Z3313 u127 127),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1155 71),(R (R Z4089 u63 63) u127 127),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u36 Z1749 36),(R u121 Z2529 121)⟩,⟨⟨Z709,Z3508,Z709,Z709⟩,⟨(R Z1344 u59 59),(R (R Z4167 u63 63) u127 127),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1965 7),(R Z2696 u100 100)⟩,⟨⟨Z872,Z3718,Z872,Z872⟩,Z1460,(R (R Z2193 u44 44) u59 59),Z2803⟩⟩,⟨⟨⟨Z425,Z3084,Z425,Z425⟩,⟨Z1041,Z4021,Z1041,Z1041⟩,Z1629,Z2415⟩,⟨⟨Z584,Z3353,Z584,Z584⟩,⟨Z1193,Z4117,Z1193,Z1193⟩,(R (R Z1797 u67 67) u100 100),Z2574⟩,⟨⟨Z746,Z3574,Z746,Z746⟩,Z1373,(R u71 Z2003 71),Z2733⟩,⟨⟨Z907,Z3759,Z907,Z907⟩,Z1496,Z2250,Z2838⟩⟩,⟨⟨⟨Z477,(R u57 Z3112 57),Z477,Z477⟩,⟨(R u6 Z1076 6),Z4039,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1653 1),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z627 u69 69),Z3422,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1234 57),Z4133,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1876 u5 5),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z778,Z3617,Z778,Z778⟩,(R u90 Z1404 90),(R (R Z2059 u72 72) u100 100),Z2759⟩,⟨⟨Z942,Z3791,Z942,Z942⟩,Z1522,Z2278,(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2909,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z982,Z3833,Z982,Z982⟩,Z1571,Z2335⟩,⟨⟨Z519,Z3301,Z519,Z519⟩,⟨(R u7 Z1124 7),(R (R Z4076 u63 63) u127 127),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1718 u2 2),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z676 70),Z3477,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u90 Z1309 90),Z4155,(R u90 Z1309 90),(R u90 Z1309 90)⟩,(R u6 Z1921 6),Z2646⟩,⟨⟨(R u65 Z830 65),Z3689,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1429,(R (R Z2141 u44 44) u58 58),Z2787⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u121 Z3029 121),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1004,Z3873,Z1004,Z1004⟩,Z1614,Z2384⟩,⟨⟨Z564,Z3318,Z564,Z564⟩,⟨Z1168,Z4094,Z1168,Z1168⟩,Z1757,Z2541⟩,⟨⟨(R u71 Z721 71),Z3514,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1348 u59 59),(R u7 Z1973 7),Z2700⟩,⟨⟨Z878,Z3724,Z878,Z878⟩,Z1471,Z2202,Z2807⟩⟩,⟨⟨⟨Z448,Z3088,Z448,Z448⟩,⟨(R Z1051 u69 69),Z4025,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1633,(R Z2431 u127 127)⟩,⟨⟨(R Z601 u5 5),Z3376,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1200,Z4121,Z1200,Z1200⟩,(R u36 Z1812 36),Z2583⟩,⟨⟨Z755,Z3579,Z755,Z755⟩,Z1381,(R u36 Z2016 36),Z2745⟩,⟨⟨(R Z919 u3 3),Z3763,(R Z919 u3 3),(R Z919 u3 3)⟩,(R u90 Z1508 90),Z2256,(R Z2853 u127 127)⟩⟩,⟨⟨⟨Z484,Z3158,Z484,Z484⟩,⟨(R u70 Z1089 70),Z4043,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1673 65),Z2469⟩,⟨⟨Z633,Z3432,Z633,Z633⟩,⟨(R u121 (R u90 Z1249 90) 121),(R (R Z4139 u63 63) u127 127),(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1883,Z2623⟩,⟨⟨(R Z787 u72 72),Z3627,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1408,(R u57 Z2067 57),Z2764⟩,⟨⟨(R Z949 u67 67),Z3805,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1531,Z2299,Z2890⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
