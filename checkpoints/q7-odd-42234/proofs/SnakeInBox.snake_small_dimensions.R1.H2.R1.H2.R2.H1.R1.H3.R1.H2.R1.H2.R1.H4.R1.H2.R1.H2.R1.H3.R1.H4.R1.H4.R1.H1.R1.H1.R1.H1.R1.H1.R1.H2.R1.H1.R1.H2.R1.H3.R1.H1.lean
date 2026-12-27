import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2438600 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141303956119745) (lf 286739) (lf 286739)) (node (lf 129204361715875) (lf 138554572243056) (lf 129204361715875) (lf 129204361715875)) (lf 55531042021443) (lf 1876069)) (node (node (lf 10671562903) (lf 3522869) (lf 10671562903) (lf 10671562903)) (lf 132503030849709) (lf 15906513101) (lf 132506789404841)) (node (node (lf 6375858207) (lf 3473779) (lf 6375858207) (lf 6375858207)) (lf 106115288604825) (lf 135254830006422) (lf 139104127590605)) (node (node (lf 125905692598437) (lf 1523770) (lf 125905692598437) (lf 125905692598437)) (lf 7084401006900703232156) (lf 139103053717661) (lf 679987))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (lf 7315365933) (lf 13893165251) (lf 1062977070778040484)) (node (node (lf 828746454143238280) (lf 3424585) (lf 828746454143238280) (lf 828746454143238280)) (lf 3557187603) (lf 14027448523) (lf 13355938164705535475786)) (node (node (lf 53330676293661) (lf 3506557) (lf 53330676293661) (lf 53330676293661)) (lf 11584834534455803985946) (lf 52232909905947) (lf 61030076833839)) (node (node (lf 127005338443943) (lf 126456320278586) (lf 127005338443943) (lf 127005338443943)) (lf 105565935583406) (lf 123710025195679) (lf 136905775456441))) (node (node (node (lf 10403094675) (lf 3195157) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 58829979639883) (lf 131407143297191)) (node (node (lf 120407194820755) (lf 3342687) (lf 120407194820755) (lf 120407194820755)) (lf 11363446580124630417428) (lf 7584096337) (lf 62129722712165)) (node (node (lf 2617548835) (lf 123155503644696) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 9224371956933029609626) (lf 1080995317645164718)) (node (node (lf 89464347826477860678582280) (lf 125358553464916) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691389105) (lf 141302345490641) (lf 208915598770268))) (node (node (node (lf 99516071190675) (lf 3424553) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 1053962173398221003) (lf 66527500754985)) (node (node (lf 10537361557) (lf 3441003) (lf 10537361557) (lf 10537361557)) (lf 35737953542169) (lf 6241820741) (lf 110016382146554406048989228)) (node (node (lf 8338730055520019054755) (lf 128654135607336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557187765) (lf 105180088500219139439820828) (lf 132507192074417)) (node (node (lf 8560081976655523119240) (lf 131956428636256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1597507) (lf 6778806307) (lf 9445872513899808129212)))) (node (node (node (node (lf 1597587) (lf 1157563659344150720) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 117111747289283) (lf 13134550210374361710628)) (node (node (lf 1677893641) (lf 3440955) (lf 1677893641) (lf 1677893641)) (lf 106114751766697) (lf 8707854109071898132676) (lf 136904835899561)) (node (node (lf 14966595743) (lf 3408249) (lf 14966595743) (lf 14966595743)) (lf 864792845361676440) (lf 991317) (lf 8855504637150434525356)) (node (node (lf 1026915284316102818) (lf 1835104) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9298010295745849426076) (lf 9298167940976811278492) (lf 2023603))) (node (node (node (lf 647215) (lf 3244301) (lf 647215) (lf 647215)) (lf 12684992683) (lf 126457663250626) (lf 1892455)) (node (node (lf 50029725442067) (lf 3342667) (lf 50029725442067) (lf 50029725442067)) (lf 12148170915) (lf 13893198023) (lf 131407546245323)) (node (node (lf 106113677910173) (lf 3408255) (lf 106113677910173) (lf 106113677910173)) (lf 103916399648923) (lf 12765561280206010400794) (lf 7449927727)) (node (node (lf 126455515512999) (lf 138550948364346) (lf 126455515512999) (lf 126455515512999)) (lf 105015844126878) (lf 14967070879) (lf 140754200477880))) (node (node (node (lf 12013756563) (lf 3227927) (lf 12013756563) (lf 12013756563)) (lf 7449468971) (lf 113813212455107) (lf 9076843046387410583718)) (node (node (lf 981871590655615122) (lf 3162467) (lf 981871590655615122) (lf 981871590655615122)) (lf 99517816152213) (lf 131955422773452) (lf 68726792478821)) (node (node (lf 3422904355) (lf 131951596797976) (lf 3422904355) (lf 3422904355)) (lf 33539064504349) (lf 53332555817045) (lf 62129856946225)) (node (node (lf 128104447402149) (lf 136353669906516) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744801) (lf 123709890896033) (lf 141304224768237))) (node (node (node (lf 117110136283283) (lf 3244331) (lf 117110136283283) (lf 117110136283283)) (lf 26941189365801) (lf 6241755211) (lf 62129454227497)) (node (node (lf 12684894365) (lf 3342701) (lf 12684894365) (lf 12684894365)) (lf 66524279119897) (lf 14765695172) (lf 132507057873101)) (node (node (lf 29140078370853) (lf 1474612) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 123709890977949) (lf 141303419347153)) (node (node (lf 1400875) (lf 128658162139236) (lf 1400875) (lf 1400875)) (lf 6644359235) (lf 7181459523) (lf 25636487262)))) (node (node (node (node (lf 2751668233) (lf 3187075) (lf 2751668233) (lf 2751668233)) (lf 3020251173) (lf 116561924366530) (lf 130307497681093)) (node (node (lf 101715094462613) (lf 3277119) (lf 101715094462613) (lf 101715094462613)) (lf 864788446912544936) (lf 6376005711) (lf 1117020816129425576)) (node (node (lf 12819095703) (lf 3539321) (lf 12819095703) (lf 12819095703)) (lf 1116998273120665752) (lf 794649) (lf 1957999)) (node (node (lf 1368103) (lf 1966192) (lf 1368103) (lf 1368103)) (lf 4362592315) (lf 6510338139) (lf 137455464104114))) (node (node (node (lf 1695919) (lf 3162383) (lf 1695919) (lf 1695919)) (lf 15906250925) (lf 663621) (lf 13208364209916567142438)) (node (node (lf 10404224882845128286226) (lf 3359067) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 837768498751226002) (lf 16040714439) (lf 129207851638955)) (node (node (lf 106113677893785) (lf 3539327) (lf 106113677893785) (lf 106113677893785)) (lf 105015911211163) (lf 122610379350171) (lf 132507192090799)) (node (node (lf 31338833174565) (lf 125357211287616) (lf 31338833174565) (lf 31338833174565)) (lf 11806208975238779568176) (lf 53332690051153) (lf 16980599003))) (node (node (node (lf 29139004465171) (lf 3277083) (lf 29139004465171) (lf 29139004465171)) (lf 11879702699) (lf 129206375243971) (lf 62129454243941)) (node (node (lf 1946378261) (lf 3457381) (lf 1946378261) (lf 1946378261)) (lf 103915996881045) (lf 5704933395) (lf 68726792478765)) (node (node (lf 11476967587) (lf 1376296) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 68725718605909) (lf 13577312605488510992432)) (node (node (lf 101716705222821) (lf 126458467762266) (lf 101716705222821) (lf 101716705222821)) (lf 141300197728433) (lf 1153045214564941984) (lf 139105067180221))) (node (node (node (lf 117110136348821) (lf 3178801) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446957) (lf 7315628109) (lf 8121098345)) (node (node (lf 14832607389) (lf 3375473) (lf 14832607389) (lf 14832607389)) (lf 66524279021593) (lf 120960574849172) (lf 130307900350637)) (node (node (lf 10773132750418941878306) (lf 119858847760436) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100906021021) (lf 139103053766861) (lf 9445818464107210014928)) (node (node (lf 10994736874783114616866) (lf 128658296356966) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235326147) (lf 15772459235) (lf 141304224751857)))) (node (node (node (node (lf 630829) (lf 3326211) (lf 630829) (lf 630829)) (lf 4094042157) (lf 125358554316997) (lf 130307766132901)) (node (node (lf 101715631349909) (lf 3440961) (lf 101715631349909) (lf 101715631349909)) (lf 1080969475564863656) (lf 7449731147) (lf 61030211084363)) (node (node (lf 1318945) (lf 3391869) (lf 1318945) (lf 1318945)) (lf 34638576115739) (lf 52233044189259) (lf 62129856897071)) (node (node (lf 1324083581899038754) (lf 116560715481146) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 4228341791) (lf 6376087583) (lf 2039929))) (node (node (node (lf 5570207763) (lf 3293455) (lf 5570207763) (lf 5570207763)) (lf 8707709976289488486564) (lf 1663051) (lf 131407277777063)) (node (node (lf 102814874558611) (lf 3277149) (lf 102814874558611) (lf 102814874558611)) (lf 33538930286629) (lf 7583965263) (lf 9224444023324234301610)) (node (node (lf 864779649745649816) (lf 102264782405656) (lf 864779649745649816) (lf 864779649745649816)) (lf 9224227824150620029082) (lf 122610245001371) (lf 131407411994799)) (node (node (lf 57728185999397) (lf 136352327729216) (lf 57728185999397) (lf 57728185999397)) (lf 11806208974138999439392) (lf 12986944728738600452128) (lf 16846119099))) (node (node (node (lf 46732801155093) (lf 3227941) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 129207314800843) (lf 66528037642343)) (node (node (lf 4093878293) (lf 3424615) (lf 4093878293) (lf 4093878293)) (lf 846776247694688404) (lf 5704933445) (lf 68727060930637)) (node (node (lf 12013854883) (lf 119858042454056) (lf 12013854883) (lf 12013854883)) (lf 68723839311901) (lf 68725987057741) (lf 141303419363565)) (node (node (lf 128104447385737) (lf 138553095848026) (lf 128104447385737) (lf 128104447385737)) (lf 9445602264933595545760) (lf 1859683) (lf 139104127525053))) (node (node (node (lf 954862087519273109) (lf 3391797) (lf 954862087519273109) (lf 954862087519273109)) (lf 11216124835161333678124) (lf 14832738507) (lf 132506789404901)) (node (node (lf 4228128799) (lf 3482023) (lf 4228128799) (lf 4228128799)) (lf 136902151184565) (lf 14899789974) (lf 132507057823949)) (node (node (lf 99517413499043) (lf 128654940913716) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472877) (lf 123709890928797) (lf 9445818464106941382832)) (node (node (lf 102815948431523) (lf 131957099724906) (lf 102815948431523) (lf 102815948431523)) (lf 1017924579749298371) (lf 15504007363) (lf 141304224686273))))) (node (node (node (node (node (lf 548883) (lf 141303419248833) (lf 548883) (lf 548883)) (node (lf 129205167055019) (lf 138555109113976) (lf 129205167055019) (lf 129205167055019)) (lf 6778626117) (lf 59930162520101)) (node (node (lf 10671546515) (lf 3277113) (lf 10671546515) (lf 10671546515)) (lf 106114751783081) (lf 14832738501) (lf 136904835915945)) (node (node (lf 10805829787) (lf 3539315) (lf 10805829787) (lf 10805829787)) (lf 136902151184553) (lf 794709) (lf 139104127590573)) (node (node (lf 125906229469349) (lf 1572928) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697964) (lf 9298167940976811344076) (lf 203416228479026))) (node (node (node (lf 13691617436) (lf 3383707) (lf 13691617436) (lf 13691617436)) (lf 90673421238059478307651620) (lf 127007486173379) (lf 1044961022799544484)) (node (node (lf 828750302635278472) (lf 3162443) (lf 828750302635278472) (lf 828750302635278472)) (lf 3959840803) (lf 14027448519) (lf 13355938164705535475754)) (node (node (lf 53330676293657) (lf 3539325) (lf 53330676293657) (lf 53330676293657)) (lf 11584825526706189451290) (lf 12765570287955625001034) (lf 7449960527)) (node (node (lf 127005338427555) (lf 128655343566906) (lf 127005338427555) (lf 127005338427555)) (lf 105565935583390) (lf 15101321423) (lf 141303956185273))) (node (node (node (lf 12013707411) (lf 3227925) (lf 12013707411) (lf 12013707411)) (lf 7449485359) (lf 58829979607107) (lf 9076870068535266394310)) (node (node (lf 120409073901723) (lf 3375457) (lf 120409073901723) (lf 120409073901723)) (lf 11363464594523139899412) (lf 132506252353743) (lf 68727060930667)) (node (node (lf 2885984291) (lf 125354526933016) (lf 2885984291) (lf 2885984291)) (lf 35738222026805) (lf 1126020867820175514) (lf 1076488969238724782)) (node (node (lf 89464347826477860678565896) (lf 126458065109076) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691389089) (lf 123710025113761) (lf 208915598770236))) (node (node (node (lf 117108257235091) (lf 3457321) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 1679437) (lf 7047274537)) (node (node (lf 12684861595) (lf 3457387) (lf 12684861595) (lf 12684861595)) (lf 66524816023605) (lf 6241820693) (lf 110016824868412175078228012)) (node (node (lf 1351717) (lf 131952670539816) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 123709890978005) (lf 141303419363537)) (node (node (lf 8560118005452542083208) (lf 136354475212896) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033730115) (lf 7181492323) (lf 1139548160517701820)))) (node (node (node (node (lf 1597603) (lf 1157563658807279808) (lf 1597603) (lf 1597603)) (lf 1053944578930204834) (lf 125907840311491) (lf 13134568226422339960868)) (node (node (lf 3825410069) (lf 3522875) (lf 3825410069) (lf 3825410069)) (lf 132503030833321) (lf 1695823) (lf 136905372803241)) (node (node (lf 10671579287) (lf 3424633) (lf 10671579287) (lf 10671579287)) (lf 1116998273120764072) (lf 696345) (lf 9298240007368015970476)) (node (node (lf 1026919682362613922) (lf 1867876) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 9298023808193998979228) (lf 9298154428528259072156) (lf 2056419))) (node (node (node (lf 148439304618014) (lf 3260685) (lf 148439304618014) (lf 148439304618014)) (lf 15906218155) (lf 5436399685) (lf 13208364209916567371846)) (node (node (lf 50031738724379) (lf 3457357) (lf 50031738724379) (lf 50031738724379)) (lf 12148170899) (lf 14966972619) (lf 130307900334251)) (node (node (lf 106113677910169) (lf 3441023) (lf 106113677910169) (lf 106113677910169)) (lf 103916399583387) (lf 12765570287405265141786) (lf 110620845065368920025317422)) (node (node (lf 126455515504802) (lf 116561118134336) (lf 126455515504802) (lf 126455515504802)) (lf 1581121) (lf 1008928926708908190) (lf 136905708339384))) (node (node (node (lf 801725406134829203) (lf 3162395) (lf 801725406134829203) (lf 801725406134829203)) (lf 4228243495) (lf 120410416455883) (lf 9076870068535266164902)) (node (node (lf 981886983952621714) (lf 3375461) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916265447589) (lf 131956429430988) (lf 59930565189709)) (node (node (lf 6644129827) (lf 136349643374616) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 53332555817037) (lf 62129722695761)) (node (node (lf 101716705222823) (lf 138552693194836) (lf 101716705222823) (lf 101716705222823)) (lf 106115557171377) (lf 141302345474209) (lf 141304224768221))) (node (node (node (lf 99516339658901) (lf 3260715) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622121) (lf 7315497035) (lf 8121032805)) (node (node (lf 14832378013) (lf 3162479) (lf 14832378013) (lf 14832378013)) (lf 35737953443865) (lf 14765695124) (lf 132507057873069)) (node (node (lf 55528357437477) (lf 102266661453876) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 121510733455565) (lf 141303419314385)) (node (node (lf 58827831877675) (lf 131956697071716) (lf 58827831877675) (lf 58827831877675)) (lf 6644392003) (lf 7181459491) (lf 25636487230)))) (node (node (node (node (lf 1245321) (lf 3195139) (lf 1245321) (lf 1245321)) (lf 4094009387) (lf 125358017388738) (lf 130307497681061)) (node (node (lf 88520954929289) (lf 3350935) (lf 88520954929289) (lf 88520954929289)) (lf 1080961229026328744) (lf 7449747535) (lf 1117024664621465768)) (node (node (lf 14966579351) (lf 3187075) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 8120967193) (lf 62129856929895)) (node (node (lf 56627600613411) (lf 2031736) (lf 56627600613411) (lf 56627600613411)) (lf 4362592303) (lf 6510338127) (lf 16712130791))) (node (node (node (lf 13825851550) (lf 3211535) (lf 13825851550) (lf 13825851550)) (lf 12684992677) (lf 5436383241) (lf 128108608643271)) (node (node (lf 10404368998033204142098) (lf 3391835) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1482805) (lf 16040845519) (lf 9224444023324234498250)) (node (node (lf 123705863938201) (lf 92369177608216) (lf 123705863938201) (lf 123705863938201)) (lf 102816351084699) (lf 138003542139083) (lf 132507192058063)) (node (node (lf 31339370061863) (lf 126456722931776) (lf 31339370061863) (lf 31339370061863)) (lf 11806208975238779568160) (lf 6510338129) (lf 16980598971))) (node (node (node (lf 46731190509587) (lf 3211553) (lf 46731190509587) (lf 46731190509587)) (lf 11879702695) (lf 129207314784459) (lf 66527500755045)) (node (node (lf 6241361947) (lf 3539301) (lf 6241361947) (lf 6241361947)) (lf 846777897163571364) (lf 6107586627) (lf 68727060930661)) (node (node (lf 12013838499) (lf 102265856147496) (lf 12013838499) (lf 12013838499)) (lf 35738221977629) (lf 68725718605901) (lf 13577312605488510795824)) (node (node (lf 97318121808009) (lf 128657491050586) (lf 97318121808009) (lf 97318121808009)) (lf 141300197728417) (lf 9445746397716005126304) (lf 139105067049149))) (node (node (node (lf 810733705035423890) (lf 3211569) (lf 810733705035423890) (lf 810733705035423890)) (lf 62126769446953) (lf 100344827939109294114947140) (lf 66528037642281)) (node (node (lf 8117414157133615939732) (lf 3408241) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11511308769138242289688) (lf 14966907031) (lf 139104127639757)) (node (node (lf 10773348923201055662114) (lf 123157382692916) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557138605) (lf 139103053766813) (lf 9445818464107210014896)) (node (node (lf 96218878664867) (lf 131956831289446) (lf 96218878664867) (lf 96218878664867)) (lf 13624729795) (lf 15369789635) (lf 141304224751841)))) (node (node (node (node (lf 147339658756124) (lf 3350935) (lf 147339658756124) (lf 147339658756124)) (lf 7315267629) (lf 1630279) (lf 128108474179749)) (node (node (lf 6789122479188201341064) (lf 3473729) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1466419) (lf 6375989319) (lf 59930565173323)) (node (node (lf 35736342749209) (lf 3416479) (lf 35736342749209) (lf 35736342749209)) (lf 34638576050203) (lf 52233044189211) (lf 7584211023)) (node (node (lf 1324114368627269666) (lf 119859250413626) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 11732417495893935505438) (lf 12913153249393756454942) (lf 206716307046456))) (node (node (node (lf 5570256915) (lf 3326223) (lf 5570256915) (lf 5570256915)) (lf 1433647) (lf 50032947060803) (lf 135805324288167)) (node (node (lf 120407060603027) (lf 3342685) (lf 120407060603027) (lf 120407060603027)) (lf 31339638464533) (lf 62128917192783) (lf 9224435015574619766954)) (node (node (lf 1008894837821505688) (lf 105563317338136) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 9224227824150619963546) (lf 1126021967399051466) (lf 1080995317913796814)) (node (node (lf 89464347826477860678582308) (lf 138551351017536) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691421881) (lf 123710025212113) (lf 1135045110511911098))) (node (node (node (lf 46732801187861) (lf 3309861) (lf 46732801187861) (lf 46732801187861)) (lf 12819226795) (lf 129207314768067) (lf 7584161895)) (node (node (lf 6241361941) (lf 3457383) (lf 6241361941) (lf 6241361941)) (lf 846777897163456660) (lf 5704933397) (lf 68727060930605)) (node (node (lf 15235080355) (lf 123156577386536) (lf 15235080355) (lf 15235080355)) (lf 68723570810925) (lf 68725987057693) (lf 132507192107217)) (node (node (lf 128105521225897) (lf 125359358771296) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595480224) (lf 6913040483) (lf 1153060609606910172))) (node (node (node (lf 1237015) (lf 3424565) (lf 1237015) (lf 1237015)) (lf 11216124835161333661736) (lf 15906480331) (lf 136904835916005)) (node (node (lf 6375612447) (lf 3359091) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 16510599318) (lf 132507057823917)) (node (node (lf 125905692565667) (lf 131953475846196) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472861) (lf 139103322218701) (lf 9445818463007429755056)) (node (node (lf 129204227498147) (lf 136355146301546) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 15504007331) (lf 141304224555201))))) (node (node (node (node (node (lf 141841429446674) (lf 1157563659344281824) (lf 141841429446674) (lf 141841429446674)) (lf 129205167022243) (lf 6778691653) (lf 13134568226422340206660)) (node (node (lf 86871620378770) (lf 3359035) (lf 86871620378770) (lf 86871620378770)) (lf 132503030849705) (lf 15906480325) (lf 136905372803301)) (node (node (lf 10805829783) (lf 3252619) (lf 10805829783) (lf 10805829783)) (lf 136902151184537) (lf 8120967253) (lf 9298240007368016167116)) (node (node (lf 125906229502117) (lf 1736788) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401697948) (lf 8265136760400524181660) (lf 2056439))) (node (node (node (lf 385055) (lf 3178765) (lf 385055) (lf 385055)) (lf 11879686315) (lf 15503777987) (lf 1062975421309026468)) (node (node (lf 828750302635262088) (lf 3195211) (lf 828750302635262088) (lf 828750302635262088)) (lf 3959840787) (lf 14966989007) (lf 13355929156955920744490)) (node (node (lf 10625612834976808796184) (lf 3359103) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 105016045559987) (lf 12765570287955625000986) (lf 7449960495)) (node (node (lf 95668787273890) (lf 131953878499386) (lf 95668787273890) (lf 95668787273890)) (lf 864796144299262110) (lf 15101321375) (lf 140754200477928))) (node (node (node (lf 10403111059) (lf 3277077) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 12175256455500821782594) (lf 9076870068535266394278)) (node (node (lf 120409073868947) (lf 3490145) (lf 120409073868947) (lf 120409073868947)) (lf 11363464596172608667668) (lf 132506252353741) (lf 62129722712141)) (node (node (lf 6644080675) (lf 126454038577176) (lf 6644080675) (lf 6644080675)) (lf 68723839311931) (lf 1126021967331803290) (lf 1974385)) (node (node (lf 97318121824421) (lf 128657088397396) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744825) (lf 141302345490593) (lf 208915598639164))) (node (node (node (lf 99516339626131) (lf 3162411) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715651750) (lf 5436448843) (lf 66528037642341)) (node (node (lf 14832345243) (lf 3178861) (lf 14832345243) (lf 14832345243)) (lf 31339638497305) (lf 12544200348022960848916) (lf 132507057873125)) (node (node (lf 29139809902627) (lf 136350717116456) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187741) (lf 123709890977997) (lf 141303419347177)) (node (node (lf 8560118009301034123400) (lf 138553498501216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644342851) (lf 6913024067) (lf 1153060608667254972)))) (node (node (node (node (lf 13020446866) (lf 1157561459784024256) (lf 13020446866) (lf 13020446866)) (lf 1417261) (lf 125908377182403) (lf 128108474425541)) (node (node (lf 88520954929301) (lf 3277117) (lf 88520954929301) (lf 88520954929301)) (lf 132504104607917) (lf 5436465227) (lf 1117024664621465828)) (node (node (lf 12819095707) (lf 3449251) (lf 12819095707) (lf 12819095707)) (lf 1116998273120764056) (lf 8120868889) (lf 9298226494919463764140)) (node (node (lf 1026919682631049378) (lf 1884262) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1564735) (lf 9298167940976408625308) (lf 2056371))) (node (node (node (lf 1433759) (lf 3293453) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 663623) (lf 13208364209916567371814)) (node (node (lf 50031738740763) (lf 3457359) (lf 50031738740763) (lf 50031738740763)) (lf 12550824099) (lf 16040714443) (lf 130307900137643)) (node (node (lf 123705863954585) (lf 3473791) (lf 123705863954585) (lf 123705863954585)) (lf 105015911276715) (lf 122610379350219) (lf 132507192090855)) (node (node (lf 1384489) (lf 119859653066816) (lf 1384489) (lf 1384489)) (lf 35738356162593) (lf 1843297) (lf 140754200363192))) (node (node (node (lf 1220629) (lf 3195163) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 129206509478091) (lf 9076870067985174806694)) (node (node (lf 1286173) (lf 3391845) (lf 1286173) (lf 1286173)) (lf 103916265447573) (lf 6107603027) (lf 59930565189677)) (node (node (lf 87650737709102135901454371) (lf 138548666662936) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860077) (lf 68725987057755) (lf 62129722499121)) (node (node (lf 128105521160359) (lf 123159932829786) (lf 128105521160359) (lf 128105521160359)) (lf 106115557171361) (lf 1153045214564942032) (lf 141304224768189))) (node (node (node (lf 117108525703317) (lf 3309867) (lf 117108525703317) (lf 117108525703317)) (lf 62125695688745) (lf 6241787981) (lf 66527500738601)) (node (node (lf 12684861589) (lf 3285391) (lf 12684861589) (lf 12684861589)) (lf 66524816023593) (lf 14295793812) (lf 139104127639781)) (node (node (lf 55528894308389) (lf 105565196386356) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 139103053766869) (lf 141303419314353)) (node (node (lf 58827831861283) (lf 136354743648356) (lf 58827831861283) (lf 58827831861283)) (lf 13356277955) (lf 106993846205060452603936802) (lf 25636356158)))) (node (node (node (node (lf 1376393) (lf 3219847) (lf 1376393) (lf 1376393)) (lf 7315234859) (lf 125358554259650) (lf 125909316706469)) (node (node (lf 101715631349911) (lf 3375425) (lf 101715631349911) (lf 101715631349911)) (lf 1080969475564880044) (lf 5302214727) (lf 1117024664621449384)) (node (node (lf 14966841503) (lf 3219847) (lf 14966841503) (lf 14966841503)) (lf 34638710399019) (lf 991257) (lf 7584211051)) (node (node (lf 56628003282983) (lf 2064508) (lf 56628003282983) (lf 56628003282983)) (lf 4362592287) (lf 6510338079) (lf 2040055))) (node (node (node (lf 1204243) (lf 3244303) (lf 1204243) (lf 1204243)) (lf 15906218149) (lf 565257) (lf 135805726957799)) (node (node (lf 102815008792731) (lf 3440987) (lf 102815008792731) (lf 102815008792731)) (lf 33538661834789) (lf 8781650092566125297862) (lf 9224444023324234498218)) (node (node (lf 123708011454621) (lf 98966247473176) (lf 123708011454621) (lf 123708011454621)) (lf 7010609527555859234970) (lf 121510733373595) (lf 132507192058031)) (node (node (lf 31339370061861) (lf 128655746220096) (lf 31339370061861) (lf 31339370061861)) (lf 11806208975238779502624) (lf 6510338081) (lf 16846250203))) (node (node (node (lf 46732801122323) (lf 3277089) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 120410416439491) (lf 7047274597)) (node (node (lf 2214830101) (lf 3359079) (lf 2214830101) (lf 2214830101)) (lf 846777897163571348) (lf 6107586579) (lf 62129722662989)) (node (node (lf 15235063971) (lf 105564391079976) (lf 15235063971) (lf 15235063971)) (lf 68723839311925) (lf 68725718605853) (lf 13577312605488242360368)) (node (node (lf 128104984289445) (lf 131956025983066) (lf 128104984289445) (lf 128104984289445)) (lf 7121298999747529801888) (lf 1153045214564843680) (lf 141304224653533))) (node (node (node (lf 954848893111279762) (lf 3309873) (lf 954848893111279762) (lf 954848893111279762)) (lf 11215908654132681343016) (lf 14027432139) (lf 7584161833)) (node (node (lf 1302559) (lf 3441009) (lf 1302559) (lf 1302559)) (lf 106115288703145) (lf 16577716375) (lf 139104127639725)) (node (node (lf 99517145063587) (lf 125356405981236) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138589) (lf 123709890928845) (lf 8892402629997261095088)) (node (node (lf 102816082665643) (lf 136354877866086) (lf 102816082665643) (lf 102816082665643)) (lf 15235342531) (lf 15369789603) (lf 141304224751809)))) (node (node (node (node (lf 1417373) (lf 3449251) (lf 1417373) (lf 1417373)) (lf 4094009381) (lf 6912794691) (lf 130307497435301)) (node (node (lf 720660063086346376) (lf 3522881) (lf 720660063086346376) (lf 720660063086346376)) (lf 3959857203) (lf 7449862223) (lf 59930565173291)) (node (node (lf 53330676293663) (lf 3441021) (lf 53330676293663) (lf 53330676293663)) (lf 11584834534455804051498) (lf 51133398278171) (lf 7584210991)) (node (node (lf 96218610196643) (lf 123157785346106) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405487) (lf 15101321435) (lf 141303956300009))) (node (node (node (lf 82814444134824463330082835) (lf 3490067) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719403) (lf 58829979623499) (lf 128108608413863)) (node (node (lf 120409073885339) (lf 3211615) (lf 120409073885339) (lf 120409073885339)) (lf 11363464596172608782372) (lf 7583965261) (lf 9224444022773874507946)) (node (node (lf 1008911880453079196) (lf 116558433779736) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 9224218816401005428890) (lf 999920078253801626) (lf 1080995317913796782)) (node (node (lf 89464347790445215167578120) (lf 119860995244116) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691421857) (lf 141302345490653) (lf 2072701))) (node (node (node (lf 10182981046451145187346) (lf 3227943) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040452267) (lf 981897982156300482) (lf 62129454243881)) (node (node (lf 6241624093) (lf 3359083) (lf 6241624093) (lf 6241624093)) (lf 1515577) (lf 51132995625029) (lf 68726792429645)) (node (node (lf 12013887651) (lf 125355600674856) (lf 12013887651) (lf 12013887651)) (lf 68723570810909) (lf 68725718556749) (lf 141303419363561)) (node (node (lf 6789194545579406164104) (lf 126458870415456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933327044768) (lf 7181475939) (lf 1153060609606910140))) (node (node (node (lf 152834129723415) (lf 3473717) (lf 152834129723415) (lf 152834129723415)) (lf 97318524526761) (lf 14027432133) (lf 128108608659625)) (node (node (lf 4228112411) (lf 3391859) (lf 4228112411) (lf 4228112411)) (lf 136901614280873) (lf 16510402710) (lf 139104396091597)) (node (node (lf 125906229436579) (lf 136351522422836) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971885) (lf 139103322218653) (lf 811091)) (node (node (lf 129205167038635) (lf 138554169589866) (lf 129205167038635) (lf 129205167038635)) (lf 6778560579) (lf 15772442819) (lf 141303956250849))))) (node (node (node (node (node (lf 1335443) (lf 1157563659344281792) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 55531042086981) (lf 13134568226422340206628)) (node (node (lf 1253401) (lf 3391803) (lf 1253401) (lf 1253401)) (lf 132504104607919) (lf 15906611405) (lf 132506789388457)) (node (node (lf 12819112095) (lf 3375481) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 6510256153) (lf 9298240007368016167084)) (node (node (lf 810742502202319010) (lf 1785946) (lf 810742502202319010) (lf 810742502202319010)) (lf 9298023808194401632412) (lf 9298167940976811344028) (lf 2023651))) (node (node (node (lf 647199) (lf 3195149) (lf 647199) (lf 647199)) (lf 11611234469) (lf 15503843527) (lf 1062977070777794724)) (node (node (lf 1269787) (lf 3293515) (lf 1269787) (lf 1269787)) (lf 12550840499) (lf 16040730831) (lf 13355938164155175485482)) (node (node (lf 10625756950164884652056) (lf 3383707) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 105016045559963) (lf 12765570287955624935450) (lf 7449927759)) (node (node (lf 126455112851618) (lf 136351925076026) (lf 126455112851618) (lf 126455112851618)) (lf 105565935485086) (lf 14967070927) (lf 1153058410315186360))) (node (node (node (lf 12013723795) (lf 3293461) (lf 12013723795) (lf 12013723795)) (lf 4228243499) (lf 12175328513094859710530) (lf 8781695141208057757862)) (node (node (lf 837756402579759250) (lf 3514795) (lf 837756402579759250) (lf 837756402579759250)) (lf 103915996995733) (lf 123159329751244) (lf 62129722712109)) (node (node (lf 2886000675) (lf 128653061865496) (lf 2886000675) (lf 2886000675)) (lf 33539064504365) (lf 1810525) (lf 62129856946281)) (node (node (lf 101716168335525) (lf 131955623329876) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744817) (lf 141302345474257) (lf 1711436585126035516))) (node (node (node (lf 117108525670547) (lf 3195179) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 5167996997) (lf 7584161893)) (node (node (lf 10805813397) (lf 3309933) (lf 10805813397) (lf 10805813397)) (lf 66524279119913) (lf 121510330671253) (lf 139104396091627)) (node (node (lf 55528894275619) (lf 138549740404776) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472891) (lf 139103322218715) (lf 132507057856721)) (node (node (lf 8560118009301034107016) (lf 126459138850916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570617411) (lf 6913024035) (lf 7449862207)))) (node (node (node (node (lf 1122313) (lf 3162371) (lf 1122313) (lf 1122313)) (lf 3288703019) (lf 125908377247941) (lf 128108474425509)) (node (node (lf 84122774184073) (lf 3211583) (lf 84122774184073) (lf 84122774184073)) (lf 132504104607913) (lf 5436465223) (lf 1080992019110461608)) (node (node (lf 14966579355) (lf 3473785) (lf 14966579355) (lf 14966579355)) (lf 1116994424494424216) (lf 991329) (lf 9298240007367613317292)) (node (node (lf 1026919682631073957) (lf 1917034) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738356244511) (lf 1826911) (lf 1859763))) (node (node (node (lf 1695903) (lf 3326221) (lf 1695903) (lf 1695903)) (lf 12685025453) (lf 5436399625) (lf 13208337187768711561254)) (node (node (lf 50031738707987) (lf 3424597) (lf 50031738707987) (lf 50031738707987)) (lf 12550824083) (lf 14966972615) (lf 131407411765419)) (node (node (lf 123708011454623) (lf 3506559) (lf 123708011454623) (lf 123708011454623)) (lf 105015911276699) (lf 138003676373211) (lf 132507192090831)) (node (node (lf 26940786663461) (lf 123158187999296) (lf 26940786663461) (lf 26940786663461)) (lf 35738221944865) (lf 6510338141) (lf 16980599019))) (node (node (node (lf 29138736029715) (lf 3244315) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 120410282221763) (lf 1908841)) (node (node (lf 2214830107) (lf 3424613) (lf 2214830107) (lf 2214830107)) (lf 101716973625493) (lf 5704933443) (lf 68726792478797)) (node (node (lf 11208532131) (lf 98967321215016) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 51133398294605) (lf 13577312605488510992464)) (node (node (lf 128104447402121) (lf 125358956118106) (lf 128104447402121) (lf 128104447402121)) (lf 141300197728441) (lf 1013431976714698912) (lf 139105067180253))) (node (node (node (lf 117110136316053) (lf 3522861) (lf 117110136316053) (lf 117110136316053)) (lf 62125695672361) (lf 6241755205) (lf 7047258153)) (node (node (lf 14832345237) (lf 3309935) (lf 14832345237) (lf 14832345237)) (lf 66524816023577) (lf 120960574849172) (lf 130307900350669)) (node (node (lf 55528894341157) (lf 116560312827956) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 121510733455517) (lf 132506789224625)) (node (node (lf 10994520702001000833058) (lf 138553766936676) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624713411) (lf 15504023779) (lf 210014103650366)))) (node (node (node (node (lf 368669) (lf 3227907) (lf 368669) (lf 368669)) (lf 3288703013) (lf 1026937276964839618) (lf 130307766132933)) (node (node (lf 88520954912905) (lf 3408193) (lf 88520954912905) (lf 88520954912905)) (lf 1080969475564880040) (lf 6375989323) (lf 1925227)) (node (node (lf 8191210140627843104918) (lf 3375485) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399003) (lf 1794139) (lf 7584211047)) (node (node (lf 56628003266595) (lf 105565599039546) (lf 56628003266595) (lf 56628003266595)) (lf 4228341807) (lf 6376087631) (lf 2023655))) (node (node (node (lf 1812111379) (lf 3260687) (lf 1812111379) (lf 1812111379)) (lf 15906349229) (lf 12101532530699875680264) (lf 131407277777095)) (node (node (lf 120407194837147) (lf 3490139) (lf 120407194837147) (lf 120407194837147)) (lf 29140480991253) (lf 1712209) (lf 8781713157805590528170)) (node (node (lf 123708011454617) (lf 1245208) (lf 123708011454617) (lf 123708011454617)) (lf 9224227824150620029098) (lf 138003676356811) (lf 131407411994831)) (node (node (lf 57727649128485) (lf 131954281152576) (lf 57727649128485) (lf 57727649128485)) (lf 11806208975238511067168) (lf 6510321697) (lf 16846250171))) (node (node (node (lf 29139004497941) (lf 3457315) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 129206509461699) (lf 57731273498665)) (node (node (lf 6241394717) (lf 3408231) (lf 6241394717) (lf 6241394717)) (lf 828761849185206420) (lf 1744981) (lf 62129722662957)) (node (node (lf 11476983971) (lf 116559507521576) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 68725987057749) (lf 13577312604388730732592)) (node (node (lf 128105521160357) (lf 136354072559706) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595545776) (lf 1153045214430625952) (lf 141304224522429))) (node (node (node (lf 954862087519248530) (lf 3375413) (lf 954862087519248530) (lf 954862087519248530)) (lf 11216124826914795126824) (lf 13758980293) (lf 8121032745)) (node (node (lf 2214846491) (lf 3457393) (lf 2214846491) (lf 2214846491)) (lf 106115288703129) (lf 16510599366) (lf 139104396091621)) (node (node (lf 125905424130211) (lf 126455917625396) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472885) (lf 139103322218709) (lf 9445818464107209818288)) (node (node (lf 129204361732267) (lf 138553901154406) (lf 129204361732267) (lf 129204361732267)) (lf 15235375299) (lf 15772475619) (lf 141304224686305)))) (node (node (node (node (lf 1679517) (lf 3482023) (lf 1679517) (lf 1679517)) (lf 7315234853) (lf 6912860231) (lf 1062977070778040516)) (node (node (lf 828750302635278484) (lf 3547567) (lf 828750302635278484) (lf 828750302635278484)) (lf 3557187619) (lf 100949364644900102929465414) (lf 61030076801067)) (node (node (lf 35736342732825) (lf 3473789) (lf 35736342732825) (lf 35736342732825)) (lf 11584834534455804051482) (lf 52232909905995) (lf 7449960551)) (node (node (lf 127004935774371) (lf 125356808634426) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405471) (lf 123710025195727) (lf 141303956299961))) (node (node (node (lf 10134659219) (lf 3178773) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 50033081278531) (lf 127008828350631)) (node (node (lf 102815008776339) (lf 3318163) (lf 102815008776339) (lf 102815008776339)) (lf 11363464596172608782356) (lf 62128917192781) (lf 1941613)) (node (node (lf 1335331) (lf 119856968712216) (lf 1335331) (lf 1335331)) (lf 9224227823600260169882) (lf 1126021967399051418) (lf 1080995317913600174)) (node (node (lf 89464347826474012186542088) (lf 123159530176596) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197744829) (lf 123710025212065) (lf 68726792364093))) (node (node (node (lf 86321931657363) (lf 3309863) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 1053955576194228418) (lf 8121032807)) (node (node (lf 10805813403) (lf 3391851) (lf 10805813403) (lf 10805813403)) (lf 35737953542185) (lf 51132995624981) (lf 68726792429613)) (node (node (lf 15235113123) (lf 126455112319016) (lf 15235113123) (lf 15235113123)) (lf 95507501207548606221221916) (lf 68725718556701) (lf 132507192074449)) (node (node (lf 8560118009301034123428) (lf 128657893703776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602263833815416992) (lf 6778806339) (lf 1153060609606779068))) (node (node (node (lf 10268893331) (lf 3506485) (lf 10268893331) (lf 10268893331)) (lf 106114751783085) (lf 14832771277) (lf 136905372803303)) (node (node (lf 6375596059) (lf 3424627) (lf 6375596059) (lf 6375596059)) (lf 136901614280857) (lf 135254830006422) (lf 139104396091565)) (node (node (lf 99517413531813) (lf 138550545711156) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 139103053717709) (lf 811059)) (node (node (lf 102816082649251) (lf 136355548954736) (lf 102816082649251) (lf 102816082649251)) (lf 55530505150531) (lf 15772442787) (lf 141303956250817))))))
set_option maxRecDepth 524288 in
private def p2438600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ba45cc87ec97bf067c3224bdd956e1e6a5edc5f117b31edc3c84bd78cf6191248cc9190f812f56545879a97a7109427b4bd1808a13ea5dac715176a2e325e7c92d0eaa23de47c88f6979b0aac3c84bcb8bde060c33e862297930e443f54bc78d822f162ee8606906b20d40154bc38cf2187a5e0c7110eed231646388c4977f1b0c3e04bbd801203145c14bbb88b628a4199854497730d2c3e2490b94221b4c4854a6994d2245a5dbc7e9176b1d3c492c9251767249c4784bb18e821aca5d7c2a706712eb603780a497572c643e24ba996321fa25d3c90b0f352e9638985e30c552e7e0268b9e974701a416c4ba1861601bc1884b9f87f613b25cec16d14c923663ca87a4903b236440e892b0fd12e6e35f8604973324ac5cbc90d11b12e561a087c4972705b41624b9185fe02925c7c2730ea12e3638a87e897170bf43d34b89948a181a5c3c7b10ace1f7a5c2c45f0a752e0e22f854497030e44554489d92620ecc410c82111392dfe5b88a17942e233a5bec4c10e9d2dee260875696f3151c2774b77880618125bac7f70fc92dce091839107652dc636487c296df177436086650c09204e48a8812947f130438a874e902b20542008a3e945b28b40154b6d8d4e1a8c235844496d7015c15f4b698e3e18b250cc2e3053a0d0c15e4825904a006a485ca1912152d9e3358811880a1812407c811101d2d961aa87c496c7016415f4b61880a2d7e3028a19119d2b163da8ac491df00ac3958839117e23ba5aec1eb03da149429180ab015e110c21e8a2696b72a4430347ef87221fba451c91311450e161f78477082d0e0e1c2801d07052aee3fc8b5915321bf455d4b598fbe1f742c08ad895df13145774b57808e021254cc37b15312d56240847d0c3d2d4e39a81a30c892d365a68b518af61c043ed4b4d957e2d325a7c1350afa17425a6c7db0fba15f454c4b4b94961172593c427164d2d262418410968f190c324873503492d162418416966b2cd45a1c6750cce25725a0c7350ef12cd659a89ea96772cdc380870316752cfe2f78622967b2cdc37f86fd167723740118b3986f61f7a59bc7db0fba0de446e4b358cde258a599c6550cde257a51dc10502220f6a46ec5731475208e41188dd11f61a8428f878296630c0409b80a2965f0ddc16a4b2d8b46173252bc73514ad2cae487879a961b1c443f4488191022c343cd4b298512079a593c7330c852c961c687ec964708cc0114b2185fe1ea258fc79505ba1ea258ec7ed16371f0458cca89122d2c5e38b8a72962b09cc0e14b1394d2232a448c02b073620dc47688909623060c34385f10dca188256fc49115bd2c3e17a889a954b0bd45524b0d90422442585c2a706c20b4a41dc2f5051e0f5240dc02b103620ea584c34b063d2c1e3c786b4960b1e543d44b0387da10a2580c7b50f212bfe062833e95fb1be40114afb86ee1f7a57cc7270fd12186486886095ef1fb457aca8911952bce57587c495e31bf437f80e700452bbe37c877a95db1e1419c4ad98dfa2b62575ca1710f52ba638b85db0c552b9e2ed87170ca218b2461c7e91512230a572c25f00652b8e33f87a495c321e444b4adf89261fa256ec2f90f5121e648d887895b7167427d48cd9236233256cc6ff00452b5e3ca84fa95ab284c38b8a7495a720744854ad190e2212e489884a959f1fb424e87ea906700ac0598833109b24544264a7194e221da44dc28f07b9218e1b68338903f218c1d8881f11352b36207802295970d143e24ac9903e218a563c78310ee249c47d4ac58b4e11642a24ac38b3a14fa560c40909d12afe3818022957b1a0c18187a6957715fc3ed4ab98f8a2ade4848ab592362462559c795156320043d24aaf8b4a13ea556c2f90f4d2aae3d8853e955316443f64aa78b521402552c28f07bd2a8e38887ea95430d0c18e4a9f88b6151254ec82111012a6e3ca8a6e95330de40114a979212246c43c82c0952b1fd43d44a9385fa1eaa548c8d110f92a3e2f18a8d8e3e18aa545c9071513249c4924a8794d2241a542c90b121a23d2541c54d0f892a0620f862a90bb241442e4a7f863a2216411888494fb1bb453dc7af0fb929e6486892a94ef29c44834a75920e29ce41189250fd5290e521887894e3208c49287ec94df1ff43d24a6d90a221ae476886a94d70a741a582bc94d3249c46a4a67880a1822532c5db0c0d298e03484ea94c30dcc0114a4b88f2292a52fc6230c42121437d802294bb188c31084850821293e2588a4e94b7081435e4a598bba1b043514a578e6600ca52ac72d0d79294e3c9879094a3177436486a0949f098c0194a4d88f6150a525c47b0fb52926194853e948f07d419d4a45919a290e48d890891b723e446d4a1d943a0012520c0c50a7d234640f88d0947f204c0024a3d8c4a187c3448186947715c40114a3986e2289251bc2ad146b0abc0064a338d6a1af411b8a3188f6008a517c453004528b64198a2b8036209e40a8826901f203c0024a298bfa116c35d4a27800a006c40789131049289637a86f30045288e3698a2186aa1f0a50fc45507f128760158813122a20ca50dc833005528663e08a17903a247250ac3f107de1aca509c6590f352846332879a941f01bc2764a0d85c6260a505c98314130bb44a84a07940e27b44fa865113fd281e50389e70cb227aa503c6530cca27ca502c0e10045) (ReplayFast.packedGroup 6 0x3dc68dc0b300ba210c4274a798bc61c7c53c4d199a2e1c5c4fc8cff136d345e4d98cff13e134562f7867b0f26190a689c40d07f134462f7861e9a1f128c2634d0d8c0e286c3658a2a9a170e641cb8a2c9a1333fc4fd4d07815e289a682cb8d12c5340e42188289a03309c4c78cff8f5e33ec2c0857f144a2a643ee4cfd860a1ea267dc7af0fb61f7c67cc37b144933de44f892899eb292c1fc848509061f6a679c5df19e529c61c88a7111f533ce2f08a1c99e333c417682e3129d33c64aa82e712d933be4a882e712d123ee1a188fa99db07dc35c4a3389da0fb427e44bf840a28ca25dc4bf097628b2675c07106ea0b52674c95105e224da673c98f0d92262a672c10f0191338e178801103853386084813a99bf1c1c011840f0c49337612e826102c1336e1028c790d69336663c86b299af00c42558cd58d7a23241034bfb92922fec4994b698bc62da2669c08509f933464c08c270fd9333e4c88b8d131d333638986a09997043c0634cc9980e331e3648604998b17743024ca7994e27e436489ea99872624660c511126d32fe25985ab005a044c3a0863709f932f62ff8cbb85521e4265cc75d0eca1aca65bc5fd0f2132ce6598cb58a1e14544a04cb393c614444a54cb18bf2190a657c2a90f2205541694cad85aa0b6c1548188995713b427584830b1203ac00a80a4995325441758936994f1b0c36989e8993f25944d3897d123627b25a6c98b120625a245fc8bf169a1f025dec4ed01de13a25a6c7c3069625cc2a68970967b0a4c1188ae9844a1ad2493c3ef0812243248dc34b0da6240c48acaeb0f85244e00f80c6921b1acc464870e918f054446349058ce61e6a481c16d14d5240616b82d50466062247fc45b08a614b447ec41309d122fe45f87c091f70a7416f88f982da0af2476c45b07f12326359822b0d79231e1138186917f26742a6899a916f05ac53248b38ff62d32458c7b9177922b63d88b3c9157194457448638f66218a449c251193d006e449801a800b224c002402b917e00aa453c8bf114d211e45f8846905723b4415481991da206240bc905102d21664828858909324144244843920a210a452c9151149219e48a88669083245442045ed922617b2432c91310c920e64868838913f246c47e488b923622ca443c91b110d20de493883690df249c4584223913e088a42bc89f111500f6463803c907b231c45b449f91f2127a239c8f908e5053647c814c8f07240c3c1483991fe1e0a41bc8fb0f0520be48087828bdb23242f6449f915a127a239c8ab08e5088e4378222829b215c0a6403d907a00f2015c839005520ae41b802a803720bc00d48299052006a40cc82b0035001640c8004902f205c0024a5b8bfe1edc52d4a338f6e28ca589c5db16252cf63fc8b3c960f1edc5834bbb8f6a2eea652c7b30fbd218e1538862973b195c5ce4b538bf62d4a5a7c7fb169d29562fb8a5494931e345244c51844e31421d1c7950745328e3fa8c5499430be45854c3b85ea30ea514c7b51451300e23b8c02993f089414a4c9d82460b841d94c9b81e2163464cc0210715325e22c86ba992b1ffc34587ac992724943f54c9182620f7a647c4b3094a1de2646c773094e1dea215c42b0e9d31563d98c54991711642fb87370d65322634187aa990f1a243d54c8587da1922471c8f911c52c9e3cb8b2699071ab42a1487b921a21ea640c7970f2131fe0c0862091bf246c46f4abd8f262af263ec10f067131ee26285d298f31ba4375802298ef28943ee4c7583fa0cda639c50f139120c6418802a98e308ac1044c6f8ab631b61ae87c498d716543f6405780ae0d7415f4c6981b60afa633c50f137d20b600d88bf10593196569879a98c7145449e4c618d861f0a62fc54d1379317620d84f6985f30bc3a74c5b946e1e4262cc59d09ed204e4098004904f006c4138872960f2c1c19b4c5784060cda62ac3670fb930e60b18c3898a70104070807698a305440c64c4f82b2055c19b4c4d924a1d42625c54d0f81312638b89c2988f2c643e14c45844e0cda621c78509f5310638f87e8987f081419b4c3d8f2a1eaa61dc18316152fa61578be8987306440ee4c378206037c09d4c358d161e9a619c6d30f852ece3698c3091ab2ecc46a4c318ea230be3e18afd956a23ca519c33f066e038c51947078df62bf2382c70500421c1a616c7b50d6930ae3348b8e98531fac613c3911305309600f801d0e11308e2b687df184314fc29d823701c6292c01143a38222045427d43a1874600b41d04c1f8b0215fc0114c1d8af615f40114c1b803e00841c04c1989821c4c32d86c30e9d305e16b82d301da01d260ac9a3068a26d2609c481098d23f647e8782982305dc3104c0f8a062672606c6850c4d302e117838098130a744c04c078bb617744f84c0581c6150a418c9131061300e1f7845e962718ac5898604980303b456c48eb922623aa5ffc29d05792ff636487c097f709cc3ab48af921a22ba48cc74f123223ca5fccb1b1719233e48688ce97e72fcc4964bf78ffe2b8a5fac7ff15b91ac63588544914324344504bf391b618aa5c1c009008a2e0a5f8c6b1067d2fbe0c181dc97db01240634beb8f2e002421280850a01246648d891897d3011419c4be78f2e2f4a5f2ca8b0fd12f8e5ea87ec976f13045db4ae38f262b8a53cc7830fd229e447f4be18ca2)) (q (ReplayFast.packedGroup 6 0x18926b1c5ef1abb19e43104d0d8bba1b2c3514d098bba1c9468648a991521ec42b687df06820c4c6ae8d0911022cec67f88ad13d22e344f5488182da19b44408bfe9a1334244568b8d13fd35763d8856d0fbe1f6c11b83811a6703b42754d2782da182a682cd1d125522a63d8856d0fbe0d043ed829d062625946108d0512563474678837b1532292c2428543115213ba682c56d1842163c3f6839112aa33fc4568d0512c1347643d82bf125f01342754005800a24bc4ca4d1b926220844948887125621ec14e839106863472497c92f1309308e124883298431ec43ef8c210fb52a3601b8d1a925f0c4c0a0c7b10ada1f7c3ed82371846050437687010046038c076854309de23962558c02891b123418f41418f6215b43ef87db046e308c0a080ed0046292c2a188a98082332a0a0c2370ada1ec427784850826008c1f78c04800b050400289730a0625ba371c6e313c5214e54e89111a911b8e28489be8d371cb43214005800a2622246c857126111962858940835f099c3aa4005828225440d7800487d70a7469941af8a0a2612002c995000a345c0d742698e2e30a20d7c993062626143ca87a90a0e24dc1828cd0800b24bc4628929111624ac14e8313035e27244eb84cd0a92164441c85070a4a148c2ec80ab015e02b421c800513da09a44fd87af1a4e1bb43ee87db0d7603c4114825d0b0a081c24181510c4909a61f58929111624c45ae85eb087a110434d8813101e209450d834702d209a4111400587d629c42ee85e11026001442988a9024a16e4232848d088d06be49688f7053a06bc2c885950b2626f46ae89cf11b2193c33d8685151a27444ea89d30e2e13043a787550f5e1bb410d827304da1f744d688311532239423186e2951b24ac5cb89290c9e19ec4e885e3151a2da444f841d09a235426aec795125621ec47d8d5c835f06bc28189bc9abf133c268880e9abb26b42838cfd127d152e3378a66835f1e546af81af0a96357269acd350f51211e18289368a9724c441089291116221c495887b053a0e441a182df193a0c7c5ff82bf063a0ec405580af02ca05a413581f110da21a4423882d00ba152c266852310720fac40b41af8f2a06bc14e87a50f5226142668a790a0e358418289430cf625126b0c9b10cf626ca0d7c795126220844958b9710f60e441a182df07622ffc0db8273035e2da43d2898b0cf61a144f94d5f94e21e546aec7a90a0626ac1828d478a2224f2680c059126505064c4814112d12f8e6a9889f14f7135440b469987220bb45f1414182820a7434c89511a020b9c53d89ef139e27a42c88cff13620e441a187ed125624c443d8ad310420af46a3879a94f70b9c336879b121221e447d8a7b0b2227644e98cff135929ee0b682e7053a19b43cd890910f20af44838a890fda0c5c53d89d910f20b04026888b09d62e7c2a3877d0a4929ee0b682e710f20af41a0866d14f5356e4da87af1a771f743ef8581144929ee43c82c1009a222c46684ed09d62e7c1fd85470efa182c29286bf14f6274a680c98b1a2e19bc6804d178b22261a680ca711ab6340450189bb0f2a33f4288894c9a0329c469d8a711a2e1e5c0b6829d11b22b8c3d48d0105ba1e5c43c8b9f0582176402684eb09da15fc209800b07da28cc27b8113197e16ac32680310349356e4ca8a711a76176c0b6829d0f2a1ea416e8b9f1a0324a468087ec9aaf19ac3cd46998d3225425dac6c109822ed234cc141132a0a7428786990b1e16444e789d70bba05b43ca88d909ee1ea4327841b05ba2e7c46b88f3151a274457189d50d8228fa34cc50f0d32193c46c866f13d91a66287898b1aae24a453887e90e3e1c8c3f68397073205b42ee86971ab621f443b88d110de181c30486cb0d9a1a641fd84e90a8e261c29380ab1459356e6ad87e90e220a74160804d13261e5427584ed0b0215fc60f841307da28cc27b81130b5612946678ae315b21ddc14689b29aaf143c4c58d571ab70b746accb051325355e0b685dd053a2e7e46688790c122e7c1604141828226226aac909029a243a6a9c5e903db134c44f414d91b60a742f1889f09aa134c6a8862d0e4220d440b81ed02ca05326a8c195032628726a7c343057d2f965f2879a9a9b24ac6a5cad31a9105060a08d3c9a9319dc3cd4d47836e0ec26a2c6230c3e08d40c34d4396aa131a6a0c9651a4227fa69fc273076134f628789929a7734244dc4d3789d21f942078a989a670d1c0b482bc828326540a08d2b930e34662c8898896971ebc3768b4b07cf307c3ed414192d2262414e87950f520b743d2867b0d0a193c68c892b125224b4498887b172e221c47b88211a56307c5a58d33131e1c7c53c85e316d218ac20d84f709fa044c2d5848b1a6e0e441a182bf17fe0c7418f83b1028208f41d9803907ce03dc50e4d3989aa134c0568a1c9a6f1ea42888d35926e0c144c14d338cf61a1432789f312be34b44f885110e2a25143aa830504e626ca698c4c113f12d2e38185f10f5e1f7411982290c4a1ad435d840d095a2d2a697c8a3104934b633d8685098227ca695c7950f520b743d28d2989d613a40268617057e0d043f24d198fda1fa41c88d19171a1c7c4f94d278be21ebc37686b30fb61f7452580f10b09349641089309a471a143104d2184e60b7c1d84d1f860a1eb268ec2bf063e32741d980cf006e) (q (ReplayFast.packedGroup 6 0x19ec61e412185c235e208ec9511a7a0014090811d0a06272a2f4c4c10e2e1d3a08ec29d0fea1fc408e85e91aee0e441a182df04e60ec444c8897112a21ec4438a89057e2ffc1f5831f0fda1fac56780d102ca03fc2c8871d0e2a35a450d45e9853a271c4ea89b717021644266854907220d0c4948a71113e221c44589eb0bb20c745ae852303d227e421c87af0dda1aea08ec5171b0a24ac4948931110e208408e8e1d1aed047643d829d138e26dc1c8834305be04741d882bf17fe0c7c18e83eb04d600dc0b285e91b4d361628b829d1322386c2ca8d7707220d0c16f82730fd60ec438e87151132225c43d888707d60afc5ff831f063a00dc06881651b09386e3f683911aef140c4d541219aee04844ca4d1785ca2dac1f58a2a8243135c69e80050fea1fc42888d17125624a4498887b1042048470d8e1d872234861a18d209c371fd44c14121910e0a744ea89b707220d0c16f83b307620afc5ff831f063a0fac090826b006e059402e883f10ca203c6a981f09a2f386c1c88d170fd9386e0028d3d0fea0c4c4d6859119a12e064ea8b81136d38661c887ec9aef265470c85171a7a135c00287f51aee346c3f54d77800a34f43fa851709ae0c4c3888d771a37346c4c14d778ada1ec43f6858f0a7614fc27584e908ee0fbc684806d00c62814063802f001a35dc6014dbf853a0d1c6df4e19800a34f44ca87f5184d385e27584e91a1201cc1f6853f0a7a007c3da8e158952117a6f9cdf30a75384e4e48e118a06278a707c6e50c3d383646386ba9c17140c4e44e098a0a272a703c6790bde1bdc3104e0593f617744f64e03872238061a18c9c9a370b7c68d4d3d9a7a26226ffc71513c11b1625e86c50e9d37f62ff87909bf734242754df98a4a11a42954df7888e14aa639c72318e537d668485429be7043c2a14125824a215641588549a130384020807298d30a746344c7382da19b468446e398e61b8a6f8c6ed0fc531a61a48c689bdf11c45154ded943637ae43381f09bd305941604b6b853a0d245b54d79853a35e2639c50318e5379e1918de583d230b26f1c34d0f86085418e4de187320e5c50d4005800a25a26efc6df116d37761c88dd69bb70c7419082a5016537664be8cf38a1e25ca18cc91d122e21bc2928523015e0c6424c8cf31071375e1a281230765375621d85229ba712c43a0400592a2001416e8b051b82001262fc55718bd001600289889b930afc0268bb90a8e13aa655c909120e221c544831f0a361fb2611c8871b910016611800519562a744918bb90a9a261a655cdcf1a7a0a741a582bf130e15342c885111772245c544804d0f7a0c4c49b8cd1108e32aa6e8c54d0b222ee458c87ec9b9f140c4c24dcb81fa36ba6e4c03700720c8c44f82471b79308e611898894ff0a741a58bb90f8611c453f88b901a6036c18f82bf111321ec44448b98ac2206445c4da39a9624726acc853057d308e6d28517000a368c6ac8c2305ba33bc582896498470a741a58d6d18461fb4495892910f62ad44438bff057e2ee418f831d0422050c01b8559105220b440c885910da21440b980b316e200940f84c239ada0a741a585950b26372448e891710f6221454482bf063e0c743f58037184535666e582dd05ce35626e5c9850a2e0a741a58d6d1b9634126e6c67b11b1341614e834b1772151c6e48d050fd935b614e834b1ad9372e48e891710f6221454482bf063e1fb401b85950166213c4218dc500b937262d78bb89adb31bc48e891710f622146b64dc798de2bac02b4dc58b26165414e834b1b8a247448b887b110a2a2415f831f063a1fac0278c229b8b164c2ca829d06962ee43e1855914fe28ac4168a1b11ce37143f5892b125221ec4438daf063d371614e834b0e4a092438e831d0dc2222443d890294ff0a7453f4d039a0601726e1ca170f85370617389929b7320ac6dc8845000201726dfc1690585368e69e85111b4536f634e81f09b7711d42634db99056286c4228d6900ba00e401b88390d3e0c8a6dbc4eb139136d65ff83eb1b6705945134db1881a13a26d7c29d07d60afc40c803710a202ca6d6c055058536ae14e834b1b522b3c495892910f62ad44438d7107d62ee418f855d1b4e212c4124da9853a0d2c415883110a236a45dc87c30aba157c4128a7f87d6085453f88769b530a7448e891710f6221418f8da7853a35c415f80550165369628189889b4724dc6bd8c269b4307c41914d9f8f2619326cec97b0e2e25da6cdc9790e2a25ea6cccc8d098d365e3d887df0fba1c0c46e48159b2a20dc30482a3102936562f085df1025001600289889b27206c460859a9b23278438a89de899f133c26888129b1f17c43104d8d82ae081a002c503000935f66be8a25166d35e61a18d78849b090c12681ba8fc31ec43f08341063e362e053853e8b6b16d41d94d89880a182a6c3ca8919a136160598a6d03e1360e283893a9b0326d45c689b69aff27ac38a89e89afb1ec42b98b38966f1ec459b4d7b860a2c12435c74f036e1d4a2f4c84f10a221ac0f88817099e17a441c4d7980b2327457082be9aef28946bac5ff03f630b26b9c7930f4d04761a1811d076535c614e834900b60afa6b7c10907b535b615f80d1063d35ae3cb84fa88d71a8c23586a69ad3213443381f1064600dc0594d6790ce286a6aec5ef0dca35726b2c5f10de2) (ReplayFast.packedGroup 6 0x208c03d8a0113760e441a182df1a3501ee4c887f30b1e0a741898e6f163e053443e887710fe21e4468886f1512225c72c8a73135a09a42cb85990f2a26c450d816d0cd207ac45289b50f5e1a7c4d584cd080e205441b80031c7e02bc2ed844700f626cc29484ff084e151c2e687db0de6132234fc7f30aee1b5456b869f011a1742539c3911c6509a63f98dcd0626163c7378b1f029a21dc544826913651a7e3f985770daa2b5c2e8803f01ce01ca0a6c7f3162e05344c188fb131505362cc859707d61fcc14e8dcd029a29cc266898307220d0c7198bff1132225c44a81651072221c544831d1cb21fac34f8dec94e726ac4e183911c661c5c5398894829b0a743f9814d11b12c5e4d68e31072238cc6e68895162e2742737c5670f6217443ed87df01d239b611b83809047208c4ca4e6b900204dc2e885d508fe128c2644e6989d613b42ba8e6387da104a70fca1b1bc2387a5f1c56309d5208e4c88801053a2f8c4114d378cd207aa411c58f131634dc67d8669131e1c542ee86c103d6208c46549d399f62e1c4e94d37930e159c3d88b370fbe17342408a9897c7163c40087951a6e1ea44c2850b108d04960928be3132138e62be87de9a5317442eb84a509912f8e4c18bc785be38e2362c50b135505362bb8d28824b1a647108991132a049459a814d199e24ac467814d131e262c0f5c16d178d05364008cfa824b398c6678801044624ac5cb8931125a24a47318e6711ee221c14e898f0e2a07ac4c6865d14f2178c5b48df1130e04945f181950d8a05344148d3907320d2418f4e6790023732731c8011c7939763f48b8d0e2e27c234cc69912a1390e28a893299f733ec2be8e429ca3169471ac5a3006535065b78af517191a666a08e35053a1a6268dcd1b1c6535066a08991132a38847288e5d132520be468882e9cc323dc3a74e5d85ce24144838a891cba398438a87eb1cc6262a732c5091381398e17389051212237c440831514b1398617389051cba242443c8e5305ce0a742bb8d871cbf05b449782c09cbb394c2c78d369cb714244e24e59872e395e38e87ea9a6f34dc5a78abf8e022afa728ce511325395607385d69a6f15dc69b4e519ca233fc729c5091309394617389051c9f241c726ca89199d392e28a89469c9314244e34e4791e61d3a722c5671841390e67d8c771c830de460e4e3f899a0a7402a80af007931de3d78c768dab15dc27546c78e2a1faa111c7b1167506fe0e181bf047e09e20f5c34702d209bc0f586c70445101e20386d51a4d38f63d78a7d06f622ca71bc6c10c09361e67f89e89a830a747108e371c6a1a6634c8d871c7a26e41c88d409c7b24144888821184e38cc4c14e3b8a1226aa6c3ce35053a27fc4db8391068619dc3cd8909120e21e44438a8907d6286415f831f063a2b3c3f5816501fe00dc0688249005620ac50d881310da21440f88d5301651a6671a83130d3238e44dc89051b0e241a71cc3911c6634943f6469993fe26dc33b86989c6f1fec4ca4e3585ce0b7c4dc4d419a820d0c68dc899112e225443d888715120fac5ff831f1a360c72719c3431a7d38c64d68e2f91f6273a716c26707a935064dc83431a8138ae3c9867f0f5516de2db83b29c530bac6ee4e1f8e3a09b470f4e278ab60d3c3e24e25869a388e36d87c29c4300144b44e1f979e1faa70dc50512dd37c62f381930c5937ae2748dd187de372e23b84129b8f029c1914dc5809a13ba6dfc241038136f62b684ea90ab1ebc6f8412790aa049a6d6c14b1b79361643d82be800b00144c44d7982da36b46ca411d905a21b41a5829d023935b61a58877153a2a2449187e917721f0c38d855d0abe35e268dcacf0fd6059407f82491a0b286c38a8dea800b25440028dce97e710443124aeb95d62ee2546caeb057d12ee2ab8984823b29ac6e58e1a800b04741a5829d09ae001425d85910b2a309c5f98d1b1ada341448e891710f6221415f8a8d063d346e16f898297e70a741728dc70b22371225dc4d7184e374468d87ec824b1c9c20f8bf315f1001669e811d000a04942c889870ffe144425d89910b2616542c8834b053a16bc5dc891d122e21ec4428a89063e0c743f5871d0e2a00ac415886d10a216c4059801701a207c40b282c28b63000401b8dbf03e112ee2c985950b1e0c4c3f38847132216c45dc891f11ee1d4c6c284bb019a387c36186d30f2a13dc56b87ab126e263c4c5808100fe1ed433d80c7158a151422d84289c3f1d4c5be4d8584de1b6c3a847538c9e19745c087aa89770e5c25d8d0b0db219d43a745b18b62156c2ac87e70b2637846858d8504de1b6c43e88f70ea5385e56b84eb007e385a6bcc6db1a1523162a68bb8824b34f400287ff023a1444092892b125224b443d8ab5110e23dc4c8834b0f861b6c3618bb90ab2151c637829d118a341418e84eb009a0b0c0dc81b50a8e13ac02682c302ca35e46d3c4c10ea935e638e81f1105a21b2462c34b0f861b6c5dc854718de0a741cc839709d612ec02682bf058606e40da87550e3635e2092c7ed072e0e643f487ff075626445c6871b1af2247448b892110f62214462839707320d2c6f08867024a156c6d38017053a035406782c31c370c8c0b281f0824b04946c28da7898216e26c2c5470ab213ac0268dbf145535e61a58bb918de1f0c2ac86db14592e063c9898c96bb)))) (q (q (ReplayFast.packedGroup 6 0x3b43f482bf0e222a74488879b0c9e1dcc3b8822f098a008a108c7db15761bdc4d841bd85ce220428a89950aee06f20e0c28d0eed06c61738d4b036106f63fb87e50dee2b64275806d128506c61738d4907220d0428a898512561fa445a8317068e0d24173829d121221e40d881bd1bc2342c4208df909aa134c02e8de9102506f617387230932149c2a38e5f132a1fdc6ad87e50dee361a0d8c909119a0d044c2892b0fd20d1c1a482e7073206c40de8c73042226520dec341072207040de899484231fdc3f288a90dee273a0e0c9cb137a1fdc2ce8e44837b1fdc4e98d5a83731fdc3ef41b18aee158c4ec41458006254208eca43057d02260a1821103e101ee677879a80a305140b9400380f6388427f80031322014404482df05ca06e44c1408981120d2c14e811d036202240e08877037907065dc8551120906f604488231771047601380290b2e36aa044c34b053a16b4044811d0363247448b887b110a2a2453583eb063a0c7c72c87eb02ca03fc682411d94e629fa044c597159e2c6453f405180062644028808905ca06e461340898fce0e5c48d8089123a247c48b887b11ee22145448d7114d60fac0d8886b0db21b0c6858597023906c656f84bd1a1502262c7834b17721f0c2a385510d86309c40081eb1002174409789871316263c3ca8adb0f6a17c45ab879080a3000c02882e50fce24dc0448917151206f2044c58f1772151c613880103d5014600187e713220d2c14e85ad130a022448e891f122e21ec47b8a8914d60afc0b2804d17c601444c385971bc206f468b86d9036106f661481b9926e06d64008d7a8363013c409843b09a620e41f284bd08e501461f58a6b0fce31a402886d908da21aa044c9850b1e0d2c2d68bb90f8638942a386d900a20334044414b900233f2044c79509d62b5c27b803f00e639ac61340519172165c685400386960a744c88bc700a21fb4495892910f62e5c55a888717721f0c712831d063e1afc36c86d30d86034c40c882d14562094044885110da06c42a881b5029607c46af80250e3a091441c80b3000617b432e8631085a387a0a5c87b02ca052c16184df107106d601380290b6202ca0d8cbc701a620945cb829d0b5a0fa445c865d0e2e37c40da408990f60a741a582bf006e29ac0b2816301a6218440c882d108a21b40f8802504da09146d78db50aa2147420388390bb217945c080890c9e00440e040898c421e9440089b080a326440d88051122e2a243f4871b053a0d2c48e887b119e0e5c1cc8a1b011205b433486d31af2181a044c1b1122e2a243f4871701122f1c1f44051922e2a243f4871b0e2e2e3404482e5072e0e645e3834b07d21b4c48e88cf0cd205b430385df0efa349c43d829d0586245c4378885123e23dc50d80511082229418c840708de37da028c8cf0cd205b430385e11a4e21ec14e82c310c2286c41a8d9510ba01440cd8db904de1d5c21981bc8363022416e8397178e0d2c14e8bb90f86389436c86d30d8606c42aa869f105a209438d886d0fd21d4c1f4892b12522e5c4438df103e20c8c0dac0af0a3a203c2f2883883630d2c3e186d30d861b647128bb901120e5c1cc81b90abe20546b68819105a2144436871b0fd224b447b8929110e24ac5cb82dd178e0a743a983e91be207c419180b300aa0b0c0d881b50c62123c3aa41b9978e0b7414e85ad1172036c069875307d21c5c3f4892b125221ec5cb8887058637c419181b91bd90fa65c082e505ba0fa469a41b9836a06e438d87e9125a23dc25c875487d31eac4008d6081130e5c1cc834b053a022448e891710f622144378a8914d60afc1f587e9171a059438d8a1b10ce07c419180d1006e28ac6b488130aa634e46ea408986961f0c36186d9177238941cb829d0e8e342c40c8829105a1c6c422885d10da1fa44958929125a218443d888714d60afc08e81651846154440b805d09a610fc41c83e90bca127c0cd874b0e9a02240e04747872e0e6414e8c6901a621f443b8ac9110a2a2419187e90e361d243a38ded02ca051c0dd44ff80f6214c27f4a738b32165c1a5829d1772389428d85530aaa0c7c5158857143624c472c490586960a744428a89063e396456780ff1b51214e4c88853132521fe369874e90a70d2c14e82e7120a24244838ab510f2221c5448bb90f86389415e8e5918d21b64361816510a60c7c65580ff1b5d214e634829d0696209408e88650a363682411c29d0696138c15f44ff80f60d2c14e899109fe1fb4495892910c221ec5698ab5110e2ee43e18e25063a0c7c35f86d90d863704069829d06960c4c53582bf120a058c0b28c9f13f6209440c85f110ca211431081f10c9e009413682451b5e07042a88011080d13fe6e0839706960a7427f82bf07d60134411892b12522b4c55a8887120a2ee43e1854718d21b64361811d0aa236da411c4ff0fd2264c38d83eb069624144848ab517721f0c63486d91a1520562af855d1a151a7e2a985551a151a6642b892289ff0d2c14e831310ee2a744428a89124624443f687e9171a2ee43e18e25120a1c4438d89fb0d7e1b6464f85f11a1615540698de713ad101e05780ab00b909a61a5829d04d20afc02684eb0a8e368c5dc426985ce214a03dc07b12a107ae09b85d0829b0b845b141258fe615dc27885d70ba2129423e84c880f71a6414e8e21024a) (ReplayFast.packedGroup 6 0x3b8e6f383b29dc316ac27d4ea78cce3a9a76fc0c50a853b7660c85571db723cc76ccab5177d3b5e26084050e9e208c3024b618aae2d8276ac3f108253b4e1f88e7e8c971e1c3254ed180de13aa767c6ef08161acc25883f89d9b0d144c04ecb851e1dca5b7c67d16dd2d6e337816d16b623ea764c36d054e0cda763c6c10d41372e50a8dca9d8b09cc4c7871307221fac761c9311d8320841d84ebf81de2d2475ec00900e93aee3db82050d753ace16b82d301da3aca75cc2a705a63ade1b4836b00453ad615485f505ae0b4c310862301da1214759c23700453ac633889f29caf090472b4eaf8d062a4a756c7c10f8a1b641a788249d571e143c48339067e03c411480229d53098c1d4802f0e7d3a9e36088109d4717c42fb8ea313153a9639c8ea38806263253dc48701e2008a269c4d314f53a861538a729d3f3a743d9857d183a2b641b787dc9d3b1ecc3ef87db06e22b6274dc7af144a0dfc3ef4e998fbe1f943c684ef0c3a0b6274bc8cf10f61f443044e958d023a4e0d0864496ef1b745bb4e918f2a2c8a747c5f30bea0032746c11301093a2e3fc828f0ef516d62da85af0f8916d649188210b693a261548e8785560032742c7eb159e03e41218a1a9d070aac2fb878905520034153826908f60fbc1f986430c9a06945e58b6f8d021c3a474c01b11d21b82522ca11148a2dba573cae70a7d3a0607880e5067539fe24284129cfb104c2774e7b88ee117273cc0e3018d39de11382069ceb0ddc1e180eb01ce1f7c739c78d05a939c607383da9cdf03ac09d4e6b81ca03225f7c2f517dd127e248849e9cbf0b5416c82fd031139163cb864c9c7f1ca43164cfb8ff633ea71ec167053e0b02719c68b14dd2bae5758a6a9a0b1edc2fb87391a0938c636f83570f85388e3ad85d286a30d440b782c49c3f16a427d4df98b321fb26fbc3d907aa1db440245df8e3e1faa1fec3fd0bbe18226f6c53b09661aca07cc0f901f61fb26f4c255052930c613983551861379e55a88969bab04bc2e74dc186da0b626dcc5510f8936d63fe8ae29b4f09cc6d3421786a20af410b83b09b67155c5dc4daf8aae2d926d5c85902e536a624d862a9b47225c55a8b649b43098c1d34d8786aa0ec26bcc1691b6535b62c784b70b9935a63f68acf1b25356e34583089ab31e1c3d24d558e2a29626a5c1a50c9934e636e8d271a6b11bc3e04d1d86b6388a446c55d0f810eee16b83bb05b111161f1844486bf2064446835e885b1d3c216862a9a37095c1494c6b873231aa267c167099d345e0d0828304c934363fd87de9a0b080c35a4cd58b1e3342655c13707b92e26336816d17121e6a64fc115021e0cea639c1110135308e040813c978b177c2f0880e97030c1c3d44b63805e10a25a7c35504e62cb638b8c30922b245415f4b2390022b723e3c8f3156a1f1a58bc837122d2bc639b826895cf12ac2a14adf821204f2542c16f178929fe37886ef004529e617f8a7380de0b52521c01f003a1c324e9c37d06fe008a4e7c7dd0fb618840788b2292370dbc1b88c1f004612143ed4141828215b43ef87db06de0dc42428022920b02f42a148b5923a1f0a454c7850f120ce419f82290715220619c8229067d21ae3a78a850f35219e5d7833d04b631c2430c1830c41214e13986730ea921061aa82df02da2052417cc2b104723344794815919e21ec30387d18efe0af2092c5770fb61f7c11b8125004612042e685d7079a1d4e0848138824b03a407681248e9b20bc302474b81da008a34dc5f70d351d261ad87478dbe1f0a215c5e1053e227a201c6d30bb6194438b84030c562c4c5cb88f508621d3a201c7170ca2176c36984030fd224ac49688cf11ee10ac30244038e2e194436984030a9f10b43a744038e2e19442ed86d311ea23cc47888cf156a2a2453286050f821f0c3f5821d080603742a785ed945612e22d8c54709d1153e38b86510da6092c1208ae711aa1d42294c2f71615149e085808489ff17e426ac5fb001912e624d849f8202286a247c04f05420afa239c4eb09da03c4566446b99d62982134c78d0f1e33520d8c9930a120b9c0d88269130910fe09b80a4887b165c57c443b85ce22021f5c72d0c890fa62618b2c87cb1ed4601853c869313f42578b02868f19843cd431b89622c0a0d8c1451c4206c44ca831b068e0e441368985184e1ff454c8abb098a1e142eb83cd0f510d1e1a3831b984e1ff4571829d131a22b467d8987131e13342f1871f14f220dc41c859710ee22d44708de1163e0fac6b88a2b0a9e10f4235831b0a510d1e3fe89850daa15dc5ac87e50f0a2b643d280e70ece175a18cc40f17850c5e2cb87e884db15dc2bd8a99135506c60d885091325091626285d684470a341ed41b18362264a108c03f00e506c61c881451c420b9c0d8858f0422272c4d587f7169e2b641228881138222cc11187d3153213142e6424593960b9c1a08349068e0c5411189c10cda1e6c48488df0fee0e444d587e7115a33ec4de89c50b2e343468542238fee0e444d582e707320e3471e8223138a26f43f28597183a0a341ed85c90ef6193c33c879b1aaa270a108c29d04222654173857709d601346ac42118682163c4ca87f70aee1b542e88af10fc906f6484879a8363051471081b1130a0b9c4408391028a0a7471081bd132a1fdc2bb82110fa23474275892b009a)) (q (ReplayFast.packedGroup 6 0x16c281cce890f2140de3c782d6a06b020c28050338bde19f40bb8a5ca0630aac154901ea05f283c03784eb0906307c4e9902d82fe0b6a815c64d0c8e17bc34a4d078bde19f432240ab8156341a69fc2ed1a7d40a603f804a905f34dc360882e8d330d2c79d8699063d409e1a58c60a04b13b45de8072a04716f42745021850607720afc15f18e1407e212800ca03b0d541d9501b973e242280cc4250c99405e2d184c8a02b13242eb4ac784aa1dda0dcc7db158e06e2809c7390e6e00ca808c8591051403e22d82069d833b04491500d884e00ca6c5cacb063e151c6c5500b8046402620784e8a00f007c07384c90b9d40161168292a0073e742754eb3830a3acc3125001802a0282461c301026e027a2dcc8c30b713ffe0ac815303c13ff624387cf0fea3ff41ed83d701d60c14011822b06760cdc61b8103055e159c0644ffd890e1f3c118802301ca3a0419c8251055a0a4c37382089ff71a047454def80d60b526c3c76d0eca08e2530c37514c128be29f853b017a28ba10dc355113224744958d87076628845b2821b1d0a035c6f74ff987622b8415e4ff78f2a13da63ac7b706de31d2177c93705de260a3a9c5d70ea617327facb59158e3fce3ee87db0afe274a7f8c7b30f213fbe1bb87890f0a0b4c3ee8afb046a121c384481d8e3e20745b44f0982ea0b4a72cc7df0fb62b1e37e89d28d3f23ec2ed8ac6862f24244838ab515123964784869f0e360c5a34fc3991c4a1a7c4188eac9e13241c5448e5912122ad471287ed159e16644188a1b1e123ab27f6c20100653fae2e7876b0ba13fa619e810d01913f9e09c85ce9fcb0d941b180229fc71f8c7f0c3711fbf0dbc0114ba185a62e8416c4e9f8fee3a7a777c2211ddd3f760fc83369f2f0cc47cb4fdb85ba0b5c6774fd98e5e3f5e39880329fa73f4c2fe8fd58bfe00327e9c7b51f721aec12e872f00653f467e8895d0cc2279a7e8c6530cda257a7e7c9ef0cda259a735c33d066e04347354fcd8bb6194c3024fcb8f5e1b9c35c45838b7a160a7e4c56f0ad6008a7e3c06f1f8b03ac2754fc385c6284a7d7c06f1f5d3bae2ee8eea9f8308cc0c64fbf80260772247c2e1091d3ef64e987dd1f7708d416c4fb98f6a1aca7dbcc1f0e153ed6242848709dd3ece0c188610c4612147594fb18ba2175423f84c89f5f29cc16b846b1f5b08cc07883869f5708dc11a82da9f5337746f38ef8995b01ac17b8cac9f4f155c5fe4e23944a1ad23acc7591c453e960728f5a9f4713ec7d0c03f010931f608a8c7c9f3f09840d24f9d8aea15e40114f9b8ad6150a103c6bb0d6609741034f998d661ae42ff8f9784b6081a74dce9b0fb535f63fa8d7c9f0f1e541818c8912ee32544bd87a9190e1fd47c34c898f26322264ac30319293e5625483f308b93e4e005845704113e46156800c9eb7042c7ad47698ba21da42e74f8f81ce04e27c6c6790c893e2e05e833c9f1307f435a4f8792ea100c4bf4f8590063b2a7c1c1370ba93e0614683de9eff020c0064f7d8222012a6ddc4a11b753dee26485cc9ef338844b54f77844a0a422e1c5c3026a31e43bb4f7597922c6477c4f73833e078a7b3c4051ecd3dc65d48bfc9edf1c7c4bc4149829207c27b6c71f16253dae77c8f6996323862663c5dd198d3d9e32a8b129ecb11e422f4b17962e1f027b1c99f02da254a5a6cb4d12a13d8616f89509ebf00742c64f5d934a1b4c4cf4f5b808a031a7acc99900b224e27abc9dd0a0e251262fcc5f137e15444e64f1380fe01dc0524ed7870a151429d80e509061632664c08109f52d86076838a950b1afc3598ca68e7b098401941b1856606c2001c1ad00051cee32a8b60800b0acc00244498bfa1122366c6971991192e3668a848c8f192c32345878e7600c439e45838b06007c2c341b1835a06c2767c6671dad05161598144889311247674b8985ce2e22493c3f1124d3b1e2ee8ec686331be418c48b78cae22da66bc4b319ad338e33b8ce29bbf195c6ef4ea78bba3a9a74ac7351d293b263d98ec89d7717fc75d4c8b8f6a322a6d6c2151b59344e2f98d129b1b09646c64ed389523c4a308c6111da539de0a88e768a4f01142934f5580c6012a7a9c1870c4932961b38ca49ea31ec43c84c17800e05f460b4f4f8f0a1e927a6c2ad0f213d2e3fa87da9e93389c6854f0d9cae3c327a3c00700e53d1600480c6947f19d451f4f4386962452592c58f16493d060378f3f85f60b5a79ec5b10f813cee1a587c29e73060c17a82d29e6f13ac01f8ad69e6b0c1c61e4f338ffe347a5b0c5db16c13cc60a881889e5f0db43f14f2d840a1ad2795c06f05b13ca61aa884111692cae4688b2a9e4f001c03b4f2587660ee412082768e8f1ca43f5824b1e350d361a687469e4700240394f2197561faa78fc21904ed3c761ca87ec9e37176c3164f198b221fa278bc34102c60b4a649c715192630aa78ac7950f213c4e1f984289e231b9c3ed4f0f8d162a4a786c71d0ea93c2e06b83b29e1315542a98a2a924f10344934f0786b23c162af87c49e0719ec3d34f01818a1ee429f4eff82fa0b6277ec3930e521faa58ac01105d62c5277dc7b70d653be61a287c29def01d416c4491892212743a74ef588b614ea779c39114ed3bc61fa84289ddf086c1d84eed818a0cf2775c6c90c0d3ba636e87c096bf1b4c5af4ee78aa21f02772c03f09f9) (q (ReplayFast.packedGroup 6 0x1a4427e8fa1011e07740b187ed1256233c30490e78a1e276a836c68109d6424c821878b1c8a0fb4006806920d9439686d9042998f0b7466350e393be14444a34d25933e26c44ae89db1286349470c43e5805e0f92870c913006200b486fcc0321bb14f486dd09309d541b671089a3133e26a44d3895312d61b2483650d993fa1c7c4fb50b79346267c4d38a45134941be17d82d4a0cf11f42634d4b8f721f6a542c6830f26352a489c913150a0e1484e90cf0f720e1429d4a8592261ee41c2863b071a098c12f839d04aa150c29d80c5064e0cbc00687e3150928365068992950b0fc485b8a8507f6193c833858f0b3a391483750678eee427c8334cc795ee1fb44958ad30f36331a84fc79d0f21244e84f810d1225435e282899ca13f427c1c2853d022a433e2d38032a167038c7ad509f805a0e1484f89130a85424e0209092a13f097c131802d150a0e343c587850f62193484f83fb0c9e433c2c790b2a0df301c3f6892b1252233c55a8e37194e41ba71bc9ef13fa38dc50050d5994e1f0a84fd09f04c6095485b87770ffe0e82869ce21219726644ce85071271427e3c58a8504be098c3c2864d0d1a1ec43c58a8504be098c3c2864d04aa00b485b838d07f6193c3bb907d21964284867858f0fda24ac46790d1213e396a868c9cb0a0a279284fc6cd213d433e1c289130a79432e3d883851012244c2ce853c9227105420c8009122542de23e8418a13f270428289daa13309541318a61077e11f43bb4387803e00841c34a8587da105231dc63b07ca00cc84c87b920ea427c54250758bea186c85b4a85a13218ec1f280330f72410c19387e3180614ec2c782ad073a0954131838d07f62a1483990752173301c32790b90d16432c4f789fd14021fb43609068a19b233c30250cb994e1fb44958929119e2ad430287c3217b26c41aa8974a17326543f6898b1256233c8405075a0e6002c85c90bd20ea1a3a864c179047142f63bb847d082542e63d1879d195d2a1684c87b920860c9c3f1863b180614ec1f28033073a0954131800b150a1a34209847d0eee419e2ce8808950b426431d906707ca00cc2fd90b70f72410c19387e3180614ec2c782ad073a098c005838d07f6104c010847d2172058c327869502ea417c3f68969150a24ac49488cf156a182c51089b0a173167485c50998c76419c1f2803304b6098c57290990bea186c61690bca18f1fb454590ac87cb045408683e50a7d426684c85ff0f6a42a2860c273136142f600390c121371e2c84d5099a17a18ec601802d0016001c1fd8413003e031c821853d0f16431c84c4d259a4a38a2863c1630b1e301c1c6864f218b1fb449590c3919e18244c550c189d6424c82150bd8bf618ec601802d20ce002c003838d07f6193c209801f004211f484c80c702c6410c29e87b10b1e167485e867f217e42c665390b113dd42fe57b860b131542f63d8815302c60e3432790b90d2a05d43f6892b1252233c55a905f2177329c30587c3133e0d2c4ba50b984aa098c3408777031e20241df8a731965427e2ff90a8a0cf18ec005909f20ce17d430d90b70066030c08a853d1806114c20850b7855a097c85ac1ff02c142ce603898b0fda24ac4678605194e42c64fe86c1140142be177879aa13f18ec84f50ad9c4201ec4d350ab934e26642868938a153098c12d86b4a14f1fb44958ad3214b01ec851c965134e000c4be50a190061dda84fc00b082a10442fa861b003e11dc84cd099213b0454086853ca13300cc572909904b6426e3c68160a133001c0638542a12f423c7109095933e268420189a4a1270384063463b805e18ec848c0310751423e71089a89c2f385c7fb508d9c42269a845c29d161142262f1862ca10f27142f189c2a10b1ec454c87e2a107031c00f8410a0df18143e09063a0c62702835c7e3077e1f6a31dc0310f720ab431d8ae7066241ac2fa861b0d0e19e48375081980e41fe30486cd12f205b44b04cc793f627b46638a0287830f141e0877694e70bdc539507d93f627b44fa8a030bbe2bd4366507b93d21c7c4f3481d93f620744fa5079852220243bb463b855a1ee4018863b15ce0cc4839906b0bea186c83bc68920dd41d617e8f08a0e717ec5294c07980e27a42f189e6a0df06a40b0463b855a1ee4017906b0bea186c8378ae7081e0cc419380bd0f220584011863b209e08e4838c2890d2541be2d387b9001614ec2258410a0d7002c835844b082541b62ee8b88a0d71ee42d3853aa0d32bd4302506780161052832c40313b9418e2ab89daa0c30b4c16c82fb00e9417e5008a0313fa35044f7505d938227144e38d411391416e4c8898f131a30644c4505988fa104282bc79709f9086610c88b8a0ab11b445c5053817a03b419e50518b5200ca7c5ceb71f15413e12f83a6a09b15bc275474d8d8217743a646b993ee15444e846b78d721e2c35b504b803e00841c44f83814a321c00a4cdb8f6e336a78dc8031f052a1e3298f1b150e1e6a77ac7b51de938e60c182f505b522ce3fd8e39116541262f784fd09f612bc7784721832a1c84316424590060912823c47d0906175a822c37d0dfe1f726e0c2a71b81410e5738c030a8541062b68d970fb61bb455f80e301da40fe5738543180613ba112c7770ee209441128687052137be0118a611bdd40f63438fb2854b0a9441b503b87f6) (ReplayFast.packedGroup 6 0x151489fc78509ed44a64bd8bbf12f142b63888e44a04f03bc07882d894eb18ec1f283c50ade409c53a867b215929d62b78a75215b42442149128a12300bc8484a758ac6139c30d8483071a193c33e83a10776388453a90ac8777437c1dd913d85520032813c3e5078a139c31d85630c36120c1c686870cf21a146a683a121be0eec489878d05522c726a6ce21134626844d3895312d61c7c1738d4d0fd52bf64fd8a0313c627d44ff902715fa306289dca611c710f165a483e487870f0c1e285d4a2730584006509d933205144b74b1d998e151231dc3e5163a1ed431d81150a5a4274896911d142918ee58e87b50c760f9264bc7b503f600cc2ff8c96a26b0d2c1a2896ca263012c00650c5933e2b2c4d8463b890610646e884130ade1514004863a963b2c74898811507ca14bc88f8fc909ce120c2d38ae50066098c8629135074144de53082d4a26b1e547318ed5082639143c8800900161a3c158830302fe44be53082daa18b44c42d3811507ca447c58e803304c6158c8338fc9225e0e8258ed1310b1e0f9488f856d0a8e0e341fd90c521622c7482f50c58c9e0fec1c683e5223e15b4898858f0ac6120c08a85a715ca44cc6039067074a3f24019826304b607041df8d8702c64312899ce6314ae3b5472243a5874a2024563c263158d44c61f284831cc6447c2b79128a25f1ffc0e0512d87ca44ae2418412a253449c27c8c0302224242893c4f709f21e147ad8544a24b244c2a25123805e04346018544a24327b45018b5f13fd447e1f2911989061062863c79509fa1e445ab83a11b971fd46bd491381ca18ee08680c687cb18ec48987b51b96446430690a9218e10341f2911f1dbe003288fc7b5222b290400650c7a18e04546e589130f6a446430690a922024452863c9132202431a88dceb705b144666e591192236244c1f28dd1222b445488ec4b30065446e6e5891304c6374488a511992261ed488b51158f6a1adc1988542a18f1ed429d4dcb9b960f94489860d0f6a42a41d44f99a202431c2084dcba22a244c1f287b5222e3e6400480330966372a7ccc63b12260f943da8dd10a86031c00f801d1daa081a6e5cdcb1f32104a88bcdd10a75445648987b504c6372c84e4f9980423e62863c021040d42761318ced1f313b96062800c94ef2e642ef49138c76244c30d8a771dca4274867906b8f722904663853a9dcb1ee4018825b04aa300c5e88543001a0c9c05e840b21f53b7e01984ab17a31ee476f4a77874229dc3d8906a94ef4274489863b17a2103453b867b075200c400684291dc942663c290429dcb13ac3ca8ee494ef244c5e8840f081a0e8484e861b0c760e3432790990752097c12a800d21be431c2c78a77214a1fb44948ab5204e1e6c16e84eb03ba018c0095027934e27ec50189ff204e25f2888ccb500c613aa863d0c717a129d64d189a50e2a29d284cc91317a2103c20683a10c3618ec1c6864f0d0e0034863858f2132437e5308ba385562e8a863d09d075200c486f4bd18742244c30d8bd10d0a19ec3448795218e4444889c59d21c1444684e83a90062300c17c9109077e2b72887c7ed12522ad44c48995221b1f142ab89c518c2271a863d09d075200c48814bef853a1a625e8d09d075200c460183a11226186c1c6864f17a21e243c2853b0a86163c84983bb218e29dc852867d22192f46489863b071a2f442c78bef218e429c886c59d22171fb449688f7220e43de4e489fb21ee280a883d05b21a1429e2c7864f0cfa429a863c58f0c9e1a1c84cc59d218d2fbe31d891307422f4484e83a90062300c12f8263220e426412a825f0c361a4c17a8bef2212004c530840b001a0aac03083baa13342741d480311806098c1d089130c36426488483c10b3a419a884c2d305b61e348498542a20f186c306864d09e6407c56d82ab07760184659510593fe278c3618a3e97a342741d480311806097c131853d17a2440e58184f697a318347228bd1203d440623b83ef082143fe7ad853ca1fb298416c50fb8472008a87cc9a9028a25fa87bc9e313ea3b744ff50f5936e3b744d7509d805e300c84e50ef853a0d0c18f4cf78bc633dc2ef50e1a11e413c0a28999134626844d28edd1339413e4bd897712e625e476e896e80931e4429f853b0092331a489c63b07ca244c3dc9043018a331c29d904f21770e74867504f92261ee431d9043018a331c29d83270fc60cbc1f283a71b42413c0188255001a0fb41f8859d1c8a419c78a88090eee1a32663c3ef0019244e48983e5198e1ec4821906da12636f2663c91307ca18ec1d0906d075243842ce83e5198e13ac84990430f1a0ea4018879509d6163c12a825f21620e341fd864f21761a3c581830309fa1ea47d0808f077e29e40ee8f8702c61fb44958929119e2ad4305899f1e7627ba85dc58f2162193c34190f121de42fa663c58f07ca0fec82f88050752095412f838d0c9e1a3434a87ed125624a44678ab5198e43c485d90d502c60d040ee83df002643ce04b84eaa1e33b442758fa100d2407c82b50ef9c4243b67b1896aa1d7182c874c9e912ba276c51f89eaa0db0f9483683a90b3a43827b7cf6f12ed41b61d0891307ca18ec1d4803104c60954870906707821ddc3ff858f07ca0ea412f8263071a0fec327906d20fa13ac84990430f0a301c12a825f00620e341fd864f1606))))) (q (q (q (ReplayFast.packedGroup 6 0x45be48e88cf225945b68ac8dbca2d70d2c191516989fa459e01f800ca2cb07dc01951638bfe3fb46164e01a25638028abc5ff03f61aea700ce010f6a455c8a38477082a45868ac84eaa2ab02dc06091550045455e8ab8e00a2bf2e645e4515d8046456e033800ca2b314ec8a48542a2af3744348872d0bee3ee28aacd750019454e84982d8981330244b4515182da25428a7c7b1208636f48a4c10f2125380670083e522221ec46e88413082a150c00f8ccb008236f2888c7b1222d3806700859d222145168a4879aa22338048a28dd10826105400f84831f36332c8888992a28b38040eb9144a29b278c4a5850713914516297878507f6193c2098415228a1a042d38429132645243cd8cb305ba13ac76884fd011a412c6fb914b941a25a28a4c909119a44b44ca5145882a14bc8a0ccb31da238844d391338a1e2672896c98b131e339c6625123933e268c87685dd0c11447e29e85cf0206437285dc99f072226c2700ce012173374420984830a7541c64d48391137539be4d18391136938066e88413003e120c6c3c53d1aef3d6c6214a1582da25fa1f2c56d16890f162b18b44874b271428289de864f43143e28bfd18290c964d489e5137625fc700894c83af0f9424183a50f720f146c383ef07e2285489181d70c3610343428327003a0c9401983a7194616342cf8545065e3c52582cb050e2e1c544f84b0593e61c7c4fc43258f7209541928f14864f1ee42a3838d11ba008c05e80ef0ad21514863858f0fda24a455a8989132a44a45b290bb1aed075e1d287b91b0e285489183f107da0fbc1e283e509060fec88f856309ce15b47e48e6f16c6098c12f839d1b3e202c347832703ae2c12193c39d0f720e34863911d21720c9c2c785449cdf0f9488f8fc9074a1ee41e28d8707e2285489183ed0ac62d8c3458255228a427c53a83249b0f0f141d287b9225a183451b8f1496c7433c7fb4a75854e45021e3c68508250f161d287b907ca0f141f78a15224639bc30d8a7511ba159c1b78d97223a00cc5b1880d078e08e419885a70a892d8e1e283a50f7228548918e6f0c360f9453a88dd06de447401983ed07de169c5b14a75878a39bc206861b074a1ee450a912307e20fb41f783e5090629d46c3856920e2008a88ec25b04aa08e2838c7b90b3a15141988327065e08e43c882550f2e41c41d351078d8626da6c3c7b9071a163405e85450b1e384c3f6892d167623dc8834a759cde186c1d287b9078a285489183ed07de0f942418d870ad2008c53a8b638f721514198832704721dbc5b14d879cde0f9424183a5078a0fbc3dc8a15224610342c680bd0a8a42ec6c34e6f878a0fc41f68e6f22661a3250ac3f107de1ee435d90a9142a0cc42a28115223944ce59d9074a24327b44fd85dd224141d63cb84f69cdf0f141f883ef074a1ee41f2911f1f92335c88f83e507f6193c7379074a0fb0cbc3c85075871a15b42b1907d1eab143c4c44e6f87ca447c2b683a5078a158c3dc91230016120c3408d87073a06948994d87901245141d34cd783fa1aea5b1cd8704722b1c3b08725896a00ca1e2c3a507ca120c1e2856309ce15b47e48725228e2014896860d0c3619f466b907516c60e7c1b1828904720c9419881f9035639bc1808cb29cdf0f7c0ee8e6f01263d5400650758c3618341d287b907ca120c018825520ea003419280c5009622c427a8790a28f1a1c2094725874a1ee4392912d0c1a446c3495123822a448a88dc79718b51c961f283c50ada158c7e4820d09ce0e942418547071a193c896861b0cf2431c88d8363051a08e40fe899300f624244838ab5151226543f587ed159e1f043e28f6f06ba263c2ef87250b2a2772392c6cf0e4a28b288dc3e5078a15b489686790ac620248a28b63a2362d8c1d351458062419c56351438a4e13e28a0c2ad0315446e1d38111022a13e2863c2a72235335e3dc90a903fa30b435d84590e8118ee08880328783263c3618990865b1c4c6184325865a0c9411c43a587ca18ec30683a50f6a42a41e090c707460ea21e0c7b500160f0466b9125822a00ca863c3e5074a1ed431d860d21520f142b190c7022a0ea2863c3a50f6a18ec30690a907ca2d2427390910752044408390c70cfa442e21484f8a18f005404e8cb29a9b0b4c16d82ab00e9244e3c88cbd1d0d0f063da800908b644921d2c63b0c3618341f2848312260e941f6840d07820454297859d218e3532607ce21181d3536344867b0d0a163407780f121c20b6c17c83a094eb167c2de85bb158e00ca1e0c63b122604541f2852f0c36120c1e08a7511b90f06489859d228218ec1d2840d0b1e0e341e08d4d0d0e442a1e0c3e50c760e942068483122616742c680f101de04542d3803304c6419c8a0861b05b60e8417a83c10d25450631d83a507da244c3068b3aa14f15a40114b3b822a1e5c2d38ae50066098c32643a592260f94297863b0c1a0f1427383a50cf604543ca85a70f2210a427e8b5707420c146bd83c91f050e9659d83e5078a158c2b68fc909ce18ec48981150b1e186c2418547071a169c83383a50d260e841d4913b0512096c57e823906821fb44948ab50f8a0eee28789e4874b04541c68687074a0eec6a64b3b8c7619e41f289130a5e18341c687972072429a53ac3a107522cec54c83c704b608e2489c3e514ea00241f783ed1226) (ReplayFast.packedGroup 6 0x264c8808411003e42947aa5105934627f44ef89b512c238a44a34fd78b1e174257ec0d707710e961d2871f147f270c28289dc84331fb4737871f0d5d01261c180b7082e075c3278049081e08646bb88051fae28fc33e8afd232a1e6c16e8cb309d601b4849802320860a243c283dd011a13f427d9083895e10a27ebd0831aef2f8c2ce909321ba410c60184a9227d0866207864f100e086433e8d771fae46548c18afc9faf16747eb50839da232ca10cc80709ae193c28b8d77043216b46fb4d779da24642024c61b2202104400f8049210619f4852880521ee441482581db02760c041eb8283219e35da882d10105ea454c884858f0682333c4948ab521a2396c8868c6113c142962ce8d76a107104400f864f2106441451fd0a521f23884899917d121e254c4ce86c311ee28fa882d10122a6163c667892b125224b45698ab511ee46744fd8965220a280a8ced0d10f360b7472d9109068231844c85153a20235de29e8d770a75420e34987970822008400f91010c9e167429e90931eb6420c5f68501000e18f431b900d041609941339153214a43e448788f7226645f438a91998d861d428a9c2d707960b62024c47d2202186c306864f070e46ac8a9867d21ee01248a5879b232b243c47b905b1329454e88089931bee012688482dd0f36241c5448cd10b1e14f402491528433429487c913322fa24244878ab511ee0862024c7890f1a0aa40244fd78b9a3f5c264519199662f8c2ce918f9f1e17428c5cb0517c945f64d2814512f508663618c61177e1c543a8874f01ba11b410c5133934605144bc4fd78942437259ec0450019298e710899c8ec326a44ce855713311abe4d0839113650576089815c870702dc0178c031be61e142d4853d021613ea0aec10b0a79042654480c1a30e1fa205bc0b7082e18345318fd702b902de20b860d14c637b4207815d0cf21a1c3da861b03ae2cf483380b7018245548ce40c1967a00b40d487b51be637b4214864f0e221d843ae86af018214fc2c7810907b60f7453082dd1c422f944d340c18182042c00681610f1213f205bc6870cf200b40d48b3d0f6a37cc404917d0ec21abc8ce80c1016e00341c182a902c13f5e6f68fd7226545f61128c2c967b1ed42d0853f22aa040c3ae875f0ba5298e20b815d0f6a18348808f990d661aec3978df31fd9057620b860d02ba322c8be840f14c62cf2899c033231e13aa86dc73900652cf6645918b00652b0e0a2896894c7193c20b860d0c36298c0ae867d1916075c8be840f09922b0c3da90db100a2cf431a8913234135be7109132967b00b43da9155167a35bc29f50db991613248ca4ac3958642944838a891bee33548d34df79c422602561ce89174102de8aa80b70d5e43ea0aeca630f6a105c30d860d03ae1a4c063840f1bda05748cf8ac3100a076c86d853f09d6039c0118ce105120c041eb41db9bee076c1ed4ac3a33e1ed486d8ac29bdb1ed46f6415da33e10a48cc87891d12057402384fc82bb0ac4019815d02b2458c12b8239232246be01191ad80da13aa8ccc7b5233200cc275918d00ce463c01186af04ae08e28d5c59d234d46a60369002a34f201c2e64ded88b237b28d2c1f7216709fc11c4b0d9fda465a531c4170c1a193c53190b30cfa322c586917d081e29848d0ce212266428a8bec7b5220237cc8604b0d99161ed48be840f14c2132485289071512468429f858f161a13aa8d1c22f0711468664580e3071208a46168739232a00ca8bec7b50822430423e9194a167298c20b861b0c1a075c34980c7081e2984859880522fa32cc275919f0b4e0c0403180ed085246641c48789045e13f404683dc961b03b41c48229161a30b28bec7b50a7614fc22c917d21b542ce3da919b08522b9e2ce90b2818f1ed488084111f321acc35d918d003e001c063802f0e81298e3da84170c1a0e0c5318e891901298e1c18387082e186c30684111d120e0c1c3919f14c61ed473c8ae7233142ce29f90b309f1467e3da802f22fa46762d4853ea3371ed422c859f0a7546668cb8fed0019465e616873d227146562d08dd4a3270c7407e80b2a323004c18681dc83e30c8c18f824703e145261aa89969ce303b4738511781760032860d1011c0346340194c3787ae0f6c1808c3682e340440b84d87a182257208ec11d0f35105e700868d082e361c1f287b1222e10526a0c98b131e264c6a089908a8316848a440c78f6a031c7f684b30a8145ce4e091731395463e3da918d08a6458c61681f722b94636359825d0d75462e2fb873922c630b40fb915d09d5462617489369b0f361c70084170d19461e4c691858e2e26428c1d14b0f3546060ce8160a2ff30a44d4517d805a1d048aa517b805a1d025a2c6d31e75105e3da8c8b0bee105c6e8841321723ee47cd8739021e00ca20bc5f719161ed45a28417070a008435d8df31fda081a8a4c5410b9e040c0634d879c02075c8a4912b082a445c20a91771b0d45e60bf82d2a2ef104c23e8dd1223f167488f51459316100c4c84d87882a0fec20991451b0d2bd657a912ca28b007c402864f0b52169c0198993228a0b748bb8ed12096452c14183d6a2ef0b7467082ef05060f726c3c413003e37446c351759e7625ca8b9c9c70806270a832c9db20ca27828a4ce010d29445e88b9043229213aa8b8c78d0f1605e40b0822905b1)) (q (ReplayFast.packedGroup 6 0x2712294cb7f0d9913d601981cf19ba094c3bb404980221ee4153860d1e2a0044024860d0f72446a1f2c7151321073e85a80328093186c306801103ae01245e887b91e5e0a9c0e786870822007c010847d0a5214dc1f2853b0b4e13d43a18cdd001913d6404822520f21ddc27a800c87cb2f441f245378022075c02487b902b914a615383610a523bda27ac25302c1073e00887b91e5e186c30681d700922f44153864f0d26104461d801f08fa41848d583e5160a43dc3c8853b0a8613d42c78adf06562f9416e82ef0146073c89c43e59d7600321e2cfb9070b46343a04049854e1ee423b83851d6e186c19b8baf218e031450281f9198d004602480c700221ec41f287db0fc61fd41e28c1b08250f1600887b1018e0f943f189d308ee45b429b4011818e01241fd864f0a6e0f1453c867f0d063744209801f090600443c984eb22b21ed48588d6f0b1e3d2a21bce21226645f44cf895312d6265c38a882e80233744209801f090619fc34183fb0c9e024c3c984eb1da201a48ac87b5216235bc2d4858f010a415c20d8cd305f2333c4958d25114228044b3894d13ca1304008843699a71ed466989949e2f333c692c92b125224b44678ab511ee435478b90ea99a742c46678d25125624c44678821198a441253cc3c5009214dc0638f3f0d1637dc6e883c7090629e43ff82f9210929e6241801f1ba20e1c0498a7909d601a48ac87851ade16a42d3842919a53cfe1e280490a6e031c0eb8dd10826007c2418f6920964234347830309d642143ce8f3f1ade16a42d3803308520a0c27e90a5811a0f52846c80b0d1e13ac84287a1060e3cfa7b4cdd10826007c241868f05fa13ac76890850f3a3da2049c78d0125421627587a90f0a4562836c403133d3e664ca892b1262233c41091050d9a262a7a5cccf226624ac4679123198a35d60a28974878b14dc06383c522ed14de20a80c7809218343428689018e1ec429b856d20821f8c207909f1e96274c2758d7701da010c011800d1aea25a43888981184e30a449888211322244e4a88d21130514de06387b10092186c3068bf31692440400f87db01261e747a840c7809219ec342861b0c1a031c207853709ce244c34286891c1725a4670c1451301244e670891305f244ba489c563122626544c08b95960a2e5461449138f6a244a670c7890f420b5a29bc0c7081e0124344867b0d0a18346708f9909d635dc29b8e0b223e37da79fcd091e7e14f2800c53d0b9a12846014f999bda10a43ca8c591bed35de8ac9043180600bc84945379da614dc7fb4ce1818e012433d86850c1a33845d88d770f0a19ec2758ed100e23da66b78f3f8b52169c7d0842909f9382e264802f094a43726bbcdf321c92ec63da918d1bda2ec2670c0490c1a19ec7698ce1180612ac7fb4ce18f6a1e544894ae79da613da063c0490cf61a1430d860d17e62d24880801f018e2b9c3c28ce10d0a1a2433d91131add338657387850f1a11f400f9101169219ec342861b19c22c8c4ca8d6f0b1e2e546674d6fa1fe13ea670c01f070e105c16c82d300c201043d187530a7a163c4ca8cd1172b24b447b905a95cf44045a4860d003e024c78a48fb93ce257c4d988fb12ed14ce500855713c1105e16c82d305fe01d2049c5431be62fb2024c049012615b45a440939326105c04980491692158c273867d0906186c30681d70a6633846b745338cf219f42a3864f15ce3f242b787971d120b643c8822f045214cc2978c43224e18f431b842704ca45c400680830065024e0248483082e186c32780930d0e2d242738b951325338686f913d21f932e67b48aca972b158c5ca8d6f192f3a2487e4b958a8e2e5471091831352242455a8540972b151c74482d905ae0d0416e879b12122ad43e289948127024c4c941db95962c645e440938092151c20b861b0c1a075c3278b490d2615bc2738fc90ac620145ca828903b60d0411483bb0d260a2432787c5123a247c48b8ad311ee2a243cd8cb305ba0f7409580930b1e0302049c093188613e476986bb20b5024e049807f03ba00340ce8c9720b5076e0ed83d7060204ec670802f1476442a5cacb95230624244838ab5151215044d489f7140226ec38b8bc8972b3a2416c8f3f045242bc5699195123a24ac6168b950e2245fa573ccf10f36242455a90f90a831f1489a896b16ca265a246d135229225aa05bc7c50f82305436189a5159626da024c4170c9e01243d887db0fc602dc24686790cfa2b9c406908506ee11dc8468e2122fa44cc4a9896b0e2a0b9c5f2858f0a75123605b841700921ec43f183411972269c4fd89f50e3e15044f18e0b081e410c4e98a99014e25f44dc829d091932e65738f54891b0e442468bc895cf02dc02485418f621504821914f0a76300c017906c8a8344040aec59d0a7502de4c980b71916105c33e867900921ec43ed87e30c1a193c2a0880d210a0ddc1bc837b079e11dc207820721823884003815d00ee400485545418f621f8c1a087db0ff6150420789d319e245f43cd8911104226040a2896d129e0e4469f4541991644042088f992182007c23e80070a810e0e6148980816f105c02487b10fb61f8c30680b70d0e031c2078ded153210a4573880c816f1ec43ed87e30c361834349875d197230b4880822919be03b46de4049882e02dc1c180490d0e42946bb9140a14b) (q (ReplayFast.packedGroup 6 0x1ec1f787b90a860fc40ce859d0cfe1a2c1f683fb0f2a13f4293898520ee0a9c84f8b20a0ef193c4c58c07132a41fc4c488d10aae247c5fe898e850301ec1f787b90a8602f4204802307e23da46f9868b0d0a0fb43dc879516c61e4414081f51fbf0ca453a82389fbb2704285894286170c2c3f44fd58f6a46327b4c07b1ed20fbc1f68fd3a27e14ea633c50918cd3da62ce8d3c9e2b0a1c0194edf85060f540e682649d773d544d38a03139226e44f185571971086610c87e89c031a1c33c828707b61d740d382649bdb177438a8ece9a6725bc0b6895697e31f8c2048fde979f3adc19b4bb18f862c36726891691530d8c40ec1f521651e8612c8e448717140c4ed432b8d921cea0e4c1f5039208e2185c71f131d06766f98ded1c0101ee03d80110f720674185838b0a7614fc83590e51492300c1959073046600c485c860d20ed0e2e185819d00f600443dc81d70c9e163c4728bd10a8637cc194832b07161f6c3ce87f10fe6427c20a800d20e6056c2c385a70066099413384f5160a1fa449688f7132231343aa86c10982276a27ac9df1a6227e45828bcf0fd110563068790871700443dc807b06160674472854306520d047b490730b1e0fec327838b082a12fe6038b050fd224ac49488cf156a435471b44158c1a3c521c5c19d0022012403d830b1ed21ee44728543065202f46f98bd10d0a1a2c1e38415004211f41c5818f0b4e1ffc27a878719fa01cc275430b833a00443dc81d7061641ac87282ad1fb90c2e3dc88e51be6423415690c2833b00443dc819d0616290429d853f145e2924061823308b200342ff8b0c8617067400881d71d760c2c1b8836f1dbe008a185c19d03ae004475d908d1ba2075c0088ebb0f72012430687a1220228d423b8539067e2f6c7f281fd115203b4239419d80221ee40eb8c3f222a075c00887b9187e42ac0ce81d700221ee461f807b0c1a19ec8608bb0833b075c00887b9187e01ec34290b480f701ec00881d7033a3aec25f881d061512fe0eb801100f6067475d84bf103b2fc484644bf80f637b425f881d03ae0044699819c903b075c008807b033a207475dc7b91d7614e43b64bf18f1e1ee429c8bf0903b20748a38edf88ee423261fc2ad187d207625f881d0d210c2e3d084770f721e8429c876d146a0cfc0fe8203004603b4006830b1dbd34ce3dc8d32989f28dc19c481d8c3618340ce807b00221ee40eb881d1faa3f4c1568205189e05827e9c7b91fa6430629c8a3506713f4e3dc8bd11be63f4a7eac07b103a18346f6819d097e00443dc81d71a670f1429c83390eda1e2483c481d8c1a067403d80110f72075c3d084770a7244043b68a350f4214e43dc833f03fa34cc01147a18f72150c19586ba8edb0ab43d0430b8226012a0cec07b00221ee40eb853b0a7e28bc22c81fd033a28dc19b419d83fa030c3dc8a41149208cc7ea919680f72074860807b00221ee40eb90eb11ca150c6f9830b21fa10543f1891b06561d743b690cf033a0992185c0110f7243ac4728df321820ab40eb830b21870cdc0ff90ce8617207487e9147004201ec20a804900221ee487588e50a8602f46f9858f097e430460381d707f6193c1a0832b07160a3c185815d0b4e00cc0ce82650e221d743f48be512560b741ee813b2186058c87981dca1fb01ec25f8690a1d7004403d87b921713f6e4c5899519bf14a44c7481d897e01ec34643a5960a1fa2185c9fb140614a44f6407b897e00443dc80490c9e183430d90c1000e0ab48758687002a0e944568e9f0fc60dbc1b88cdf21ca2b7c88080770a860cac0b081910b1e0c2c052881d00f6243c46d898d16d227142868946874b12fc306861b218243ac34380110f720ab402481d70c9e43f447285431be60e940fc833706c60ab43dc815d0b4e419c40484f4874b02f44728cdf0b1e0ab42d381cf03222074629858f055a1ee47ed815d074a2f9287ec7b9055a14ec8728c031a4a00c40d450f5a0ce13d2875c011218212fc02481d70f721834156861b0d26437487288e51be643ac2d381cea1d7067486750e58f7214ec29f8477017a008a86ec2ad0c9e07e4692833703220d8c844c99322961e6c48788db160a2634844898ea18300448358f6991ca423225fc0110f72075c7b48c8b1a0a12fc15682050066030c19f44bf897e42d600890ab9ba2423283cc00d0c6b0abc3c844bf9ed217dc00881d720f20ab425f863517b541e67b480111a0a1ee464581d720f2423423b853921561e2419c833f0452008c0768033022644c2855ca3517b542365e8800ca0f300447cdc7b922293da600887b92086031400687971ed131365c6871518993da62fd8f4c9e7f12bc259864c9def0ab42fd81cf034600ca692c1f902c1334e4c88d3712a12ea65828ba8988b1a1430083551ac243d44d541c98392099250aca1512cd14ce29989c69877237c35148a186aa31823d0c205067d012600887b903ae0a9c02487a10906139c7e48eb7188a431a3d0c0110f72012445082a709d601a43d0907300191e860248ed100221ee445087a11ba2104c85c8f9b0f2a169c214852709f91e86153860d0c36103c3c887a11d712dfe153836114e529e620790c6914301247688cb303ae004402484eb11421ee46e8815c914301a403882a70f72103c75b8023066e07e400640499692012420a45378aae) (ReplayFast.packedGroup 6 0x365c406881d0f72440420884cb19ae0fb42c38545096a030c01941d78f72082c03d848303ae0e1c01180bd01e20ce415682af1639122e22d800c870f075c03d820b0092120c00e858d2202104439286930c1a1ee466b8587070e030c56e800907da2f3c2d685470a2e122a56ec3ed003a120c7f28add051200cc25a85c70b920f6a245c693181e2c142454c0f94061d5628489ca8917161c3278c0f123e245c47b8a89199e2644245803303ea09f413281912111122e3f58101091612d425b87550b36395c40d88c0981f1f143e09129034e0d5488347258d0a1c925e7c61b218e3ae403a809109f11c9602484bf9ca6264a0d3c97916ca26d2024c04900f6082c2418415009201ec7e4820b03ae103400887b9070e03143ca81a6882b398c7fb41a9a18e0a9c1138bce809306a434681a900f63f2410581d70c1a186c206801100921ee420a90dd1dca0e1a20ac7b919ae14d425f41a980f6158c2b68fc909ce15bc10584830a8e075c32781a91cc613dc3c387890f0a10541f78545224e335c34880c30e4a303c0bf90c6981f264c8c18909156a26543e08b910d92439a5c8c50f13bd1c961458fe5186e0cdc3b5875d03ea1c9220ac20b00f6120c0d48e6309ee1e143c487870ada3f240eb83fb0c9e004475580c50a6a003466b81f9066e0d047ed41a980f6158c2b68fc90416120c0eb860d0c361a1c20680110f72303c2a280c5018610543c4800d03f205845c881a9101200c487a4c0f8a6a3b4c75584f6870f15141c38881055e331a5c8c28d1fca08e220ac1a7055e105259bc67b083114be11486ba8417082c2ce83c79b9e2622105c07b0ada082c1e3852d0906151c1fd864f0a5e398c76a8c451faa42c44ca916f0f8128d67f2833a8a5f01ec7e4820b0f2a14c429781d7082a1034008838714692bd63fa8b369467303c84e46e387b61e8c1ea43c7841601ec298852d0a5e120c0eb83fb0c9e1a14345867f078e398c76a8419002a0024005856f09ce3f242b685630f2a16a45b18a330f223f5437182b117ea021456f8b908dc707d44ca833b0682337c4c5420b80f6082c2b38d3d0dc51e8612e87a0948f0dbc523420b9a7a39e457a807b0a6214bc2c784830a8e075c1fd864f0b3a163400e80ef01d603c4700904f04164174858912120be1f0448b8a890a0a36443f4420b900a193c1f883ed0016186c6ec820b1d7619f48d082db199e0b74495892915a62ad43cd8a0313f62efc4ff4ebb8b0e43dc34983a51dbe24a455a80b721a1376619d8baf04b2094412e8dd91c8a0f6c506918b21ed380603d84831a7a10642ce85a720ce39e457a904f00f6120c69e858d01e203ac00e800b0a6214bc2c781d70c9e19e47a5820b1c023aea7a5c33b04a209743bb880907aa0b744c9858f1cb62f9438f8f178a12270a69ec07b0ac634f273ccaf507e201ec2968fd5209d2bd603d81d70022120c20885310a5e3f2425fc387146a22021c3c2ad03f20cfa0d3cf91082901ee03d800907de0fb41f88f690502069c7e942818f621f8c3ed85431be6427c1948e78834f069c140858f00f60fbc1f8819d1ed2002c00481d7209e00b425f859d20ee0fec3278419003e024c1c386831bda2bd41d243878042007c32781891e2e0e1c20b84369e2f37b48588f4b05f23c5a6f6d0b11bda280283bc3ef0c3619ec205907720fe2654667892d11ee26244c08c27221e30541a289b7183226ca83fc2f914c2442283bc67b0d12438225fd04f005a163c1f6800b00120fec327840d0b3a1e5427584fd20ee1a0c846880b097e41fa846cb81010941fe0168303050642940425077805a193c34790f11e9742c47a5504f8b4e4142622c5a916c52fe6259873e89eb168401941c9854e1e420d3d07f0b3a01ec1f787b90a8602f4140858f07e206747b481d7211a07243ca81a709ea1a0c8588991131a37b42018bf889eb1ee42c783f10f2a0fec3279076834f002c327867b0d1210542c381a7054e0ccc1328ccf04ce24a427a8ab5132a26248278c45221942363dc83ef1be6433a83fc59d00f60fbc3dc8543017a37cc140858f07e206747b483fb0c9e41fc8678add216242343418c07210a39746f6892b219a2fe2846c79515ba42c41f883fb0c9e1e441539085211a37b225dc4bb131137b64fe89cb13de37b44f2508d97f2332c46588d11512247c5c687c10a6f14dc4ef4bf993d2418c5fc5085938e140c4f0507f80f60fbc3dc8543017a37cc140858f07e206747b481d70392433a83bc791054e333c53ad0b1125624a44678ab5199627bc53a89ea9997332c662897894eb27a44ba88a1136107261f883ed07f6193c2068409004629d4341827d0b0e072425fc341097d29d60fa868f0f261e441948a7504723e6612b82531b3d332e6628d2712c12b7630d840b103b3f9440e802285033da414087b121090cae14383da850301ec1f783f1033a0a042ce8f690d1619fc342858f001600241fd864f06562b7420c801f00420e1c0498189082e0864710892b119e448a56ecf6900f600241f783f1033a1674140832b0cfe1a2c342858f07f6193c603898b19a226544958f99119e3b4483f432b8cfe1a2c34287ff20ee106400f8ccb0a861e1456e89951c42268c4d0899d133e0cac4cc42819ed21ee414090858fe21f6a0cec7b5033941de84282f91bed0a067b486850502)))) (q (q (ReplayFast.packedGroup 6 0x1c9637380110e4a1d74244876b1a951d7637387250f623f8a25fc41d009212fc4e485031e0a278a3aac9a71c3222b2392c7b111ba14b4298850186de07f466b878f067902ee20e80490b1e1b9c3d887251dea14fc29d845308b23b4c3aa875d22aa441c019800d0176011428080228eab1ec478847258b1e12fc366c9c90ace3842267c8cd113e133c304441d883a01222d8c34305c60ec220ec6e70022107225fc6e700221ec42b6853f0a761f8c77a87db09de114c3ae8a0522aa0dbc849441d9e0a4302024d0890c9e145c20e8049097e27b45cc8a02897f012420e90890c9e12fc4f3907b13d21fa44958b97151e106c284850f1382276c814878518b112fe844841d0092301c2d890d90eaa0eec25f87e88b63107402485b10d9a27c44d086c91ed626cc284850f0a2a270c4ee905f12891b3620e80492112301c185892b119e2e6c83b40d781ae3c922d8c7b90092107484485b12052439c84487b92052303c32790890f7240a41dd85170e4a24ac5cb8b910e3e1b3454747258fd21c7c5c845b19cca1d5478b8d3d1252319c72d859d0e3e3762024c049132512fe49588cf19bd012625f87b52112012481490e6809312fc0248725125624a44678ab50a1e41ac4f289dd0bb62e6c7a485b121f941ae84487b520511c967aa8049083a12fc2b18724a053158c0ae8dd1179d1c9628a859d126e1c94668404980923d52482d04f21c1012625f90890ac613a43da80491ba2241463c4f4b9256233c5cd84e89e93233c5cd8c3699bf2e6c5e74b6d802213a2460c28f05ea200c53083d69037192c50b87488973018c814441d883a264a24dc5930b2a389c7a4882519be1faa20ec58f2112193c28b8f4b21ea10744f389e909361e6c287851513b612e44a1449b921e241c46d8a8916d22a3c2ef824b0936040440d441da1ea3d2c8448c070b1e43940d6864f0a2e41ac4fb89fd21b210743cd850f0a2a27944a684b98ac61c94460914a883b2424487890711be236c5448b69151e177c125849b097210740808835114a21745b68147033141ae87a8f4b211241ac7e484e900921214386506ba112301c2c78021003a41dc0248e7f1cc62e6c6e886bf0016234448f87c10a8e41ac8935113825a424a61bcbcf186d443e1b4817f054e0b4a87ad0890b1e43d43b2876718ce17342b2841920ed3d2e87a8c790dd61d9c3b287b50b1e42248878fc91e9614ec0708dd109dd443e2c78c67221736442e651098e922092883c5ff0e5e441c019500f8f6a002c2fe900ea20f1cc48b1510590062a9287fc80321e62a9287ec99d177225ca280c1f70d6a1e1c28050f78a1225ba87ac01120ed43ce09785c91fb24282878c301026e0f7a875c9a1159626ca874c7b521d143863da90e09efb0e3419f4a41855e29047be80329f170a9c7c58022a1d3364451748ad915a26e25ccc9f513f61c7c36687e91732082a718c2af1481377e1ce839f00650c866ef8a171c6105261908149063d43968448690a1c33f2451750c983f643227b8c9d30fc5170e3988287073a170c1ed424d849a1fac120824b037523b62fe88ec9e6311c43024f0b922220844848ab506b23c2c3e24d35956a233436e8d351f993c163da85670fee3c42244c45309113ba61ae8f048ab315647744b9b8c9e0fec5cd80489a5f089c79841b98f62159c3fb81b8888b125c22246cd8fd224a446f8ab51256233c7b88eeb0d9a2dc4528846f043a037424a8d2f0889040e08180df027143760b68eea9bb3237c55a8bfd1bb22942631c50918c53ace0108eb2a19f268438f89a2a19b01a427750c393322f244d550c198ce42e62b684e89a6327e44ef8d310e9d34fe4c889511a7e260a755c5671d5542d66138980a167157c2ae8824a15715140728a7ea11342244c950a780d60b6a852c491093623d45cb8a8ea11b0f044ca50899fa641da83fc41f151d41de2878509130a13a42b18988a0cf145449b505f8b3a158c392505d86960a7418e4fdb8a2a2512178c2e705e224d27eac515127136fe0ca8dbe823f047c51648c18ac63b4240dc81b1182143c2cd4fd38c2e0122730c4c11cc13ee638b898c9ed32c143f54f5f86c608ac19b4c1991ee30627a5cfc90a7d3bb622f8bd09dbf0cbc22a85449d770dbc46e4eab8ada319a73cc2af1dd90f1622d83f91f7212c41e24b1b96361faa700c59d18cd37be29f853b017a113c0114dd98a8e10e429d4a41818a290444083390a8a3f246c880f108f216321e9c5cd07a6173a6e7c2f71bdd315e8548c569b231594853472f88b21cbc7dc432b873a0caa69ec7e90e3e396a66fc729106131160c290c6986f283c6594c0f8a1e27725f9c011179f158c2744b1d88aa00ca56ec0211ebd20765d7833d04b60822392c1371fd50f0e26183c28b0f151406281f903ea0034210807a841727d454789fa818f247448f88cf11ee332c874407b8066030c2a240118092082c03d87b9018e004203dc20b009201ec24185871cc641d22c3c58700921034008860d2235161e024820b00f6120c20880c787da41d2024c04900f6120c063841883af1e5428040c78b0e1e140eb80c704160fb427b458783ae031c1f7820b00f60fb42a280e51eb613e20ebc61b0c1a0124105807b0906075c5f983ed1fed0e1e4958cce83af1c9430d860d0092082c03d848303ae23742b9856706de) (ReplayFast.packedGroup 6 0x276c4a1839102411cee71089a0811f0124047862f8f62234a235c2351f5611ac16945338d82324a047c08f131911ae021807487170b9449b408f88d6012404786890716382a047c0490a663fdc20d8ad70f2a11ac1c5864f0d1e234c3da8705180e42c40088bcf09d213b42a38fc9009a00fc81283071702023c604880b1f0e0a244ca8b130f820d2c48e887b172e0b0c61c862e8a6701241c587950a66444427b87b5083642c439d8f3d9316100c4e38b051ecd1cee4f789cb19763d9a299c38b1e7a1cec2998ded0806418a573cae70a7530668be90f91626100c6ba473ba16237b43e0873b123e27ac4ed8c1913d13ace12f81aa99771c5c5004ba58e2e27aa5cac02f22f52e464d489cb13ca25344dd897f20e2048246aced303ad1dae243870e88d71dac2358fd309d2193c024846b0d120e2c3b58fd3179e2e443da89950f1a1e2c7e481851d66189417c86bf1fee264420d898f172a2e9446a90c09723234c0244b5b8bea32ea0adc2a9195e1e440ad8b9088d701245ad82fd0ed60e2c79e870500222f3c3ca88d309d21ea43c6856b1f9211ac405476b8ed626527d4c50b12991dae79e80490ed61a241c5864f1dbb1e545828edd1d2213dc20d8991131e1b0c5d288db172e24b447a8c2921813b764c88fa7130a3b744c44fa7a002271260bc2a9182d1dae4ca80490f2a0e2c589876b13d6270438b8f3d216227a47ba8edd13622c8c4ed476b871601245898f3d21621cec7488403136e27e438f8f748e77100c3b5873b13c13cf650b80489c5308b411782d898bb1ed422985650a752d6e1c5868e962741b44d2438b80920e2c50bc7b511a71e543b2d10709f50e2e024868b0d0a193c603838b0ffe1d943fe801111a626844af89e713ba27c44fb89b30d920d145ad8ef90a5225dc49184051042270c7148a0f1289234e4ca838b0eca004402487fd0ffe1a143278c5d09d2151c7fb841b064e24745cb8a8f131d0e2e02486850d16193c469838b1342257c4f389dd13e227dc36487950f520b7450b8977069605b479d88151239285e16e82f9164226cc7d489448717265432780490d0a0e2c4c58ff70836263c364871f151e2c4c46b83fb156a3cf21c5c8d300921a14327838b13ce27744f889c313ee1b242028fa7142e331262ec0490d0a3db4700891715123174840c9e92176177a1c5c8d30716272c28189e48717012434288d3130a0e2c02488d3130a317662e90018a06277a62ec7950d921c7c62e8f6691a7234c2b185cd09d21d9c00848d391a60124342864f200226844f389f1138627dc4d98405068a14a27b6c9cb135626644e289c121fa3db2800c0490d0a193c3ca84f70836261454e89949edb1b247ba4a9d9316263c20286c91ed9234e0248685222a1e14800868b0c9e3a443d482dd132a262c4c288d3080a4202469c8d3153a2d344c0511f80120212800c563029613ac59184e91a12400288ac04922231e5456d910789ee3b4c7d250fd8e3e271287ac22d04660f6a5ccc701173111ae23591789f4b14ec7d285448f8f0d143e38b8ea1cb060411c4783853a34844108782a1c31c0c0bd8624a18b061431250c1934226944d18713134a254c5c78996a15712b422f4a6d94da02ca798c46f1e61424e4ba85db12ed42264db834312f541ee25884ad07f200325c1c0451706151423c853ea0ef089c514506b88b63bd4855900ea0bf06046b2460f8f1e183c1694ccd8bc6333281fc459119140a686287c10f8a3d743698345136d3e2e17a817505b53d2e17a91369e930a241ea4f0588f21512397cc790e5d37961a28ab5110e3be418e86bf1bc93aae17389029c2314dc4fe4e01864e1d8483185370d923be44d58fa7135d378618083dc9bb344d43e14ad181662b4413b4d4d94d625a2358c0c50d6239e26a5c78905a934f63c4806b20dd349617d80a503b20b6a66fc07f0019320e8ac84ee913b22742ef4c59944a15cc3d88a390fbd303e289850d137d30060fe8e78973709640ab81aa973315c43ed4b91846608bc0ee4b6d80da2f8a4faca250fc509f637a889304fa388c35d84ad0e81269e05e8c831f1522b617a83770ada23742b9817f1a9912e606282af09711f867d58fc880930124844868c8ed7271c20189ca8ebb30043ed475580720172398c7f90fca0f7c0988ad8854b357c152880e8e4b0ab469246cd855a0cf2267c2510eed096e12d8338897f0a7441b448983ea0cda071c7b10ada2d6478887db15b23004071903e883f1bfc1bc87e4883b31e43988cec84173f941ce83da8373001c03a40bb85ea05fc0ee4049809202ec0dc856d041612248a784e8841701240dc87b10ada422429d8dd1217106e620e89c91722193c84480490176107436689ed1392301c25f89a71c22272420289fb13ea1fdc0dc897d053a1c944958929119e2e5c44384cf198a082c35f841f1bc21f82392c71f179222b225fc41d1392384474f8048883b422405d8049083a12fc2ce90e6897f163c60387b1097e38042b68abb1e96086225fce01091315b474e876516d910760248eab083a42240248eab222213a220ecc670fee308205dc0490f621b9c00880bb083a12fc39289a70eba1d54495887b091225f414e8b9113922aec3f184ef0682013450682be89131b9c00887b11ee23a6c3b584889723167470847558e4a1d523aec56d0d99)) (q (ReplayFast.packedGroup 6 0x27cc33a895e9ecb15147b2853e896b14ec25a85710995425659a89db13d627a44ae8b8d124a369a53bca77151d424e4b4898f130626444178950a11f1ee446e85310fae07d419e4a17936e285c4d84c39987225ea840c98b131e1b044c842818f720a02836c1810c4d4196006807f1ce90c2e185898c85030a043f1844f1fc1414e2938544a09308d40c7504597560302820c25703c9293611b8a4c8213042448b503f890a106262ccc591d7514d629a8cd6951b2a343e2502f9a861dea299c9ab1382271c4e2853312ad1ac606287b90d6240bc2a250339a5e06241198ddc934f0db44d38c010019269e46e8d8f0de6269a817c4531d6d2936387876b1499401e00f801d0e15400600e818514bd3ff631280110c4114d629a833a9f7b22041044ebb8f721f6c75d87dc9f6f116c03d4f9388b61af27c3cadd0ed52d861578c7d11022d840254f6d8f7200b4061853f0a8a11e464d8add0b1a0cf40778a411eda117c00582089edb116c102800c9ecf45144ca4f638306360c7a1c1e703c6094c0d54e0f8be2383a783c35514423c1c5b28d1d08e23d0a68fc68b1a3d304e3bc8c130ee53d5e004800b05613d0e4128829101e216402a82bf05860b7c0b9438f871e43ba756ce251d59269e3da89a694831ee452041258fe6049279ec5ad00091f663ec8ca2995b0dd465645018dea14026f7c7b91bdd38c63dc8e309677109459d4e9b85f640ba0cec45b0339375e3d78e9a9697375c5a54b518fee411460e8e5891671fec4598b511531031e59a80c6934f269c0114a41818a29025f8c7b317e12076153881c9e5f03bc80347d98fb23ff2788c0211f7932b600e8cac9dbb194c3a34867854e219a001c2b30005065e2f381968a031ebc2804c578f6e315a03dc7b900f506a601081a89aef139c6bb4b3b8bf22cea0e7c2ad039d3b3e00590328e43178c3904a2f8f6e28ba75fc29d1e8505063d88140883b007420e4eb58f6a40fa600c7b7180102ee14480ba833b17f40ce4cd78f6e335a523c7b3148d39ee14e916a9cf31ebc7884e758f0e4122711c7b920a538362438fb69bcf1ebc71143c9879239d248dc7b31235336e2ff8cda883f1fe420f44678bea4382222c467088937763dc8e78987f1edc61f476d8f6e1db26ebc7b1208136660188f929b1f1ecc7974d8589ce3afa18cc5ef0631329e1f78e7a94f708dc53d47198dda363a0cbc719032e18b260cc6f70fb52a7601b81f08c5f215c31041218c5e0482536c47b0e11285e4d7849b13691c7e283894889371b0476741499b321dea090c7950242023c3d287fd15662a744ca8981160a260c1e08f74824329b409082f9060637da090c9950242052450b8a6d05fa375c4c64149932a023c0a48121194e26044c68989130a155c38f41218242202c7c3412194da05240478c19093626a44e589e5137625fc84790710241126e536898d09360c1c6fb449b981226146c2899d093625026c2c5570a0e361449c4dd79dba196e331865b12c5365e6c1818303ce078c14181aa8e3f263c38f81db1305361649d89470e3e076a6c1c17d1d69306660c87b50be21b946b8c61f0c4244047064d1f860e1eb2653c7b50be21b9430f8621220206140be820698bb018416a4c198f6a17c4372861f0c4244040c08177040d2e960be8a5c90af4404294d18d1cee1aea24dd135135e126c4b943278be6187a0a4c08f064e0524559879509ee106c4f789f71352023c53789bb140232ec8af88aa82930c9c04788570292200474887ad0606382a0a4c32710ae425429489e713d627044d88345174a42ec0ed8f751792151c2af855d0d7e329c36186db12523bd48cd87b518ba20b4443919f006614fc436823b014e0522294c3270f2a13dc20d885722221ed460c89f3138626cc4f883450cce10142944c19a1623cf2589c8011a3d215e42b83269613041409c4a9d8f6a444242bc7fd1f0d126e1c88856864f0c9c536898d132a126c3b28b13153a306418389910806234a54ec2dd05fe2a744c24765a0ca279224dc2f90606425a193c98d13120c9c4ca412182420c1c4a6432794da1d941938b090936155c6eb896896130b7417f898513022a762ab8d831596248c4108ddd126d215e17080590d33361410d449b933227044d58f6d12de0a741c887b50a7e029c5848699110e215c36e86df1252248c24d8e1894db023c61e47658eca29b4181830521a529b63ff90008ecb1ffc6cb44d18082038403a43279f0e1ffc26883271311134604787951386134439d8f57060e1eaa268c7950a8e1eac16e82ff14d90c9e4c08795011e1eac16e8f870ffe151c28b83271c4235c46eb830721261342193c795011e1eac7c387ff0a8e0bf44c284f708361d943da8995153a0c9c5998917151242026ebc2dd0a2e35c46eb89a9132e15041aa891d10f6141c49c830718123d8c15e4dd79ae20b74710830711a6176c2684d7193323d9c183906c9a9b142c49d4a6d934227dc4ee89b30d5e25148758de71bad134661384d1129a26ec090897e89a3309c6048541226a247448b887b10722a2444284d10bbe31ac3f5831d063e25a46a68729011235c4536506d939624f44d5896f0a82379c7015001811e1eb27c3c08f11b13d9e71089989b2f023c17c87ac9927198c4ae4c3992ea1b044bc4b998f62365c5cc89d291a726c44cf89751382) (q (ReplayFast.packedGroup 6 0x2e1c09087930b0e43a40c787b9149e38c43b6800d0de2116c01987391219063e09087930f723edc83c407b8f7204840c78e1100f617ec2fb84ff018a3c040eb854515ba00c4225858c83af1ee406281d71e0101ee090818f0cfe2c9c0908793031e19fc12f82ad1c223db403d4331803e326212fc121031e19fc3dc879304be1ccc51786430a8a108c772425f831e384403d81210f2619fc527839f0222030c3dc83310a8a0abc00683f3154d063e3dc8121031e00c412f85f90bf617dc00680c51e02151423c8c7115ba16362c6820901e23772638c18f0f72097c09085fb0bf2003406285451e0211e42fb8031005e01ec7f08ddd18e2328c1d34b8588b22e1212fc25f17d30ab43dc907302412e1639b8a5a89530ab43dc857111ba3f840fc833c84bf063c01881210f26097c2568a2f09522a1212fc07b031e04843c9825f0f7214ec2a28add017a0314011800d17d2102c21183f895cf00c4458c02f074d097e3dc91351fe23b7c006418f8f7204840c785f715ce467c06281d79e0a22c20c7c07b1bbe075c090907d0cf61a0c12f9049055a002c3dc81210fb20cc477b818f00422b745c25049824241f433d868304be075c15687b902421f6419880331dee4124682507d80f6097c15681d702421e4c7b6ca4f073e0cc2520c983132a12ec88343318f7204843ec8f6c84bf01ec6ef812100f61ee43c9907d02421ee403d914706622aac2a2853f08f2117c1f9825f1fbd0cc6090867b03ae01ec52080c50662003477a8f8714512906090867b03ae01ec3dc85450a7e11e422d8f870b1a42a40778a410019451e0eb807b02421e4c52791a12362030c3dc81210fb2451c2a283f3146d468606191a0949f3a3c5728a4f0c89468609087b90fb214fc2a28c9b08f2116c2c6800d01de0abc89bc25b1481075e09091a700f604843c981d717770ab47a84aab84c61cfa197c3e52125075e3c9913503ae1ee47f8832f155615142b98bbb001a0fcc7ef826304bf097c6cf4bbb9776003289ac2af1fe1075e3dc8793001a3fc48da832f0ae615145dd83f3236101ee3dc812103ae19fc7088e3109fe2c9c58e807b0ffe384471881210cfe1e4c89a91b515ba44dc01982870e6a304a03dce111c62048433f87b90f2644d400691b523420fcc03d85450e6a02f4322858d04a6121c23f8774a36b1ee429d853f01863a3c1f9800ca26b38c43dc876d226a31e28d0ce1115ba048433f87b90f26192432187350e7a082406187d919360cea76bc42720e92fa65738121001a3b5c50fc423143d2b9e27f81208fb30a9c52945358fb21fd455e44b58fea32920ebc7b902422b9c8da81d71c623e1c76b84ff0a6a322c25a4b1d855a41ca29ac12103ae38c427f8ae70f723b5c8da8f870eda12d625a82ad14a512d656e800d203e0fe423c858d1d021e8410441d7824246d457387b90ae23f8429a842703ae2fa427f84b48a6b15c429a85f7234114d62b887b90a6a22c458e51b58f723c0427f8b1d8f261e441568a68896b0484018802f0f721e4c2b884190f220ab41578a3720f6108c58e84b48edb1db48d9cd05006546c6324864304c21cfa8d5c7930d06068432451a78bee467c2b891a1916213fa8cfc1211e0213fa7efc73f150937fe4e3871513891c7e6ff87150e3d14d62b88fe111ba15cc3dc8a2503fa14d250bc9b1136a177450b4bbb944a2eea747c6490e7a190a573c7b902421e4c2f78f4d0f220abc534d01f1fed28be25684a90c851dbe32284b10c911d9e3fe8d1e8b0f00842b28a2e82430f1c2ce812114d21ee43ca859d09f63fdc3fe87a50f522b9c76986850d1636442a2858720a602542ea84c30ece1dbc7788fdf0f2129a61e3859d02422e1c8a787950f723d342ce8b871fee106c5738ed30a8e15a46c8916f0a8a03140068e8f07da454c3278a69132946768b1894c95ff1ee457f51978bc61a8a8cac65d171d464604685ce9f231ee412d8ddd1f2130c632e8c30992716843b64aff855e2bfa599cb331926279a8c5c341188f311c3f64fa99f52272a8c1c7730e223c828bfc235031945ee6c88deea2ef267c4d089a5080626a28b8c27f041545be2f881fd14fe1aea8b6cb810d1e1e9262cc7f318b145ae00981e69463454c518861ea2c725144a484031285069e36181a694d326344c8898f14d22efa8afc0950b9d455607c83b2a2a7188c11a861ea29f3d9c4c6476d9f6e030c718876d00193ede016802f1f6d3aee1838c86970f1fcc2b38b871d763f8424085cca28f00bc7b6410982121f028a2c2f90f55450600f801d0e1d2ea65d487c0a27f0f3c12d50fda1fa270a534ca69151d1c2e243870aa27b37f40064c3586061ffc61a51398606321a89bc7b9005e00b4061807b041211e451a5135817a122c2a247d98fea1f64652512f8f2a3c3a894c68b1e691ac63dc82a70f2237f400680c50d6216a4279803300960b3412d4f4d8bea3d3212dc25b0679449e3bd877104ae0a42891c3f51fed44866a389dc88cb351c232506380c20032708c7f11d763a742b98ad88d931f143e18e110d92418a88ac28503c937f61568dfca0a713dc27d8ed320a54446383861ea20f26545b28968a1d709cc4a850e185fe30f2860c99d137e26bc4a089730686053226dc4db057d3d8e34482fd1ec542ee4c48d478a06351a84bc9db13c23a9c4ef465b8cb6) (ReplayFast.packedGroup 6 0x29368ba899c949326a487789ba948f0d8c13f83d4948317bc2068f4d20f1287e0d08d0691f73f9419b48a99f4a117c7b2801f1eb51f9e15390c706d2089c19e47e187e632c2399c5f90f2104f609e80e71f891c7e004800b056232da353c0330e7a4102350c06309d9191e768806f05fe1f8417f8a0f00221eaa299cc09123a21ec29989688c23374435b858d9ba2184435e458785fa443a29ac8fb134105060a090b88a670d5415e4531919a1304723449b8556294a225c7391d2510e652e8d45030e008420843878fe61e9212eca2f07e63a3a0c7c121154e0042063c79317a501ee39c86bc80f3177424d404b8f72048403d818f0bf217ec2fb804b01860454298404b824201e433f879300961ffc3d2404b818e01e470881210cfe063c2fb85fb0bf21e3c03d87b90f2613fc062853900621cd412d825d0096191c572844a809713cc02582cd0f5509761988c9b1dd9031e0908db500f3161c03c8121031e17bc2fb85fb0f1e01ec2c787b904ba1a0c2d384ff018a00cc819839d04b6328429a83412162031c6f6425d80f204840c785f70bf617e43c7807b0f721e4c2d3825d001a403406287a5227e1eaa03cc12100f2063c1c384ff018a17dc2fd878f0f7214e412d83410242063c2f785f700f6163c21c836d0242063c2f784ff0c661a0c2fb807b0b1e1e4c27e807f0a66424c6ff871f21c514ce4d88d7f21290e1e03d859f0242063c3c787b909fe0314019825b00f604840c785ef0bee163c1a08387087342c453443878f721fcc2b38fe114962f4203cc121031e17bc2fb85fb0bf21e3c2ec807b0b1e1ee43c985870b1a12bc0068033018a13cc12d804b0f4a1eac16680ed1016423c03c8bd1060e10e41c381e915fe0e342998ccf12561a846cd87331afd1a86667892b1f4e24a446f8a170d4242543998c38870f1a9c6cd8d7f070e1cce4678cd31f4d1a9e667892911be1a9c7d3458d8242063c2fb85fb0bf21e3c03d87b904ba00c400680c50a730e9c2c6425d84ba2b94555864684bb09740198647001a112e12c8afe84bb2fe412e8aff0019063e090818f17ee112a298c02d001a0abc2c644f596a600ca245cbab0fd1112e03d85a9031e112c6be807b0242122c33d8a4d09ea2e1401944f5824201ec0c7844b1afa122c33d8a4d006635f433d8a4d0d061e4c254c1a51e7d122e3dc8793050229d4747444b831e01ec0908793089614d425a839d0a6200cc5fc84a9095e2a14140444b82421ee458e81210f721f64225867b0e0a00448588683031e01ec2c785871bda122c51b800d018a169c019825b0682031e3648917018e2a243f48d7f080a37fa245c009143e00cc80f839d0f7229241fc8539089e28d2225c1210f722c74090879300f60a04527803303ae2bfc454418f80f604843c9818f0cfe0a042258b5320a1112e090879300f6063c33f8281089616a4527848b0065112e09087b9031e1f64708807b089600b42d080c30e66003427a83f31be62b7464d8209193d13d63dc812100f6063c2258e110f2619fc3ec85a10b1e190c38887e912522ad4520444b8f2619fc1408a4f0896003401981d715fd112e3c9867f050200244544281895e12cc321418f82421e4c2258bbb089601ec0c785a902421ee403d8793226a13d40068033203e2cec5248281148e0cec46e87e71fc10a060908793226a14c429c828107f22a9e2428b368fcf113c2a144f58f2622a2225c7b902422c7409087b90fb2063c03d87e70cf613d42258a4d0066030c399800d08b637cc7c386b3002218dc4764a4d8f72293253ac425223513d609087e70cf61ee40c7807b089613d4526cd050e72080c35e853908b629347c8444b80f604843f3867b0d06193c3dc87d90b1e25a44ca8b0d21aa42f48588a211356112c6674a6997622652524c25904ba367a454d01f1d1d1f9e2c381210f261db640587a48e67044c08a8b608b1b3ef419f45878b3a01ea245c7b90e72080c35e8aff09150ca612b82530c89075e12c825d0c89063e2d3807b824201ec2fb818f03ae13fa0c7c333024101ee03d8121031e0ca433f87fd0e66130c3bc87710462442a225c40514e90ca65f483288847142c4a44333884e3fda194c1210f72063c03d8329170e1e4c199867b0e0a004450f8c5a866704843dc818f0f2628bc2a280c514d10ca63dc84590e6e3ad46c8853a831f04843c9818f0cfe29bc03d425f83fa1bac35a418f97d201ec5c3818f0242108c33d87050d061ee43ec81d70316003412f917b11520d8c01980c30b0d097e03d8b870242063c0eb800d08461a0c33d87b90fb2062c38290b10c9e0ca422589950b0e030c19980330b1a151c6c8823904ce26443e089171512247c47b891d119e097c3a8458d8f7237bc29d823907e63e622c3c1d7001a1a0c33d87b90fb2062c5c387050a8a14fc1f98d911fbe07d488e833a865301ec5c381210f721f640c7867b21621a0c327834108960ca452485450a8e10e44ca87c5123a247c48b88cf11ee238c544825f13221d446c38a51131d112e09087b914a5108e0c781210f2646c40eb901e84bf35fc665825f080a14ca12fc7e7199d063e090818f055a1ee4839418f8242063c33d807b170e1ee42c390e90992097c2118f01180200cc53d8d048847436c006845b1219097e3dc8b871f6e324c0068107055e427c2ea418f80f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeb63d985771235056e0ad858f064a15042a38e171a550c961d6892282b7056c02684eb0a8e2c620e3c11309ed056e604815b113221ec4b489831a9e26020adccd1125621ec0ad90710649056e6048969057e0d541a5899680871e5483c90930fea1fcc0ad87ab1e6a2a4c16e84090a72071c2bf856d0fae1f2c021878f0bee17e42fd8ed509da01348b3916915ae109c2c785ab18fa3024667892b10f60fd449a893b1a9e24e21fad0950a2225cc84b89ae80871e543c883f5050216ac0899057084a104c276804320490fd67fb8ad7084a011c2099024852b14444c441c78a72056c79a90930f2a1eac3f9840900262a4c3fa907909d213ac6e88df5038e16e41f684270826007c01080731e6e010c2c785ab005a0a540f0863f0f223fc43d783f5199d16e627e84f7022641f20e3c1c70b5e104c76a8c848b5f007c0108073000e063229cc15b1e6a424c3ca87f30812004c54987f520f216e42f7840f081a16bc275853915ae415c25786a1030205dc8ae46a1881a17bc38c862111ca2afc38187c91bea019c7b285ab001a3ffc01682948b5f307c3ea8c7e8a73459c7d081771bba067c01687190e7e341a204c79502b62a4c79a90930fe61fd483c85af0b7210341a4840909d6420c7d044098a4e307c3eb87cb0faa060458686210e3200343c780830812096c29c45b982b6424c2748c1f0faa41b22d7c15b1e6a1e5454981dc8b0f1ecc7f08c4e8a03044c7d04409960a0e0c1fac931075b208413ec98912d224dc4c18e0313010776847803e82b7424c83c86890d06056c74d864f0fe61fd43ca81dd183e13a4275806d00c6008c24284090022003413e87af1bfa2d8213ec991160a26241fa88f115120c2c2d783ac83bb193c3f9879504fa13f427b807f0102163c0ee8b05061624b447b899113120fd68408b7c83bb007451281dd002242e20eec01d144a1ebc67285ab095614040ee427d8042193c3f987f508363b4c73186a109d242e42a387cb0faa09f42c3915719ae0fd40064587980e2c144c58587075b1fa43f583ad135e16444d64587925624b45cb88f70c5627cc4ee89f109821b043a743ad9322263c4c39081131216442608c4d075a16e213ec0211cc613a43ea87cb1da6106c32787f50f2a07745828587180e09f22c3c997136a438c4d9427d84fa24ac5cb862b131909f63f48bc91f19077638f91570019056e34190930f461a2432787f30fea41e43ca90b309d200fc85c8c1f0fae1f2c3ea858722f21e3c0ad8ad709fa163c65f841b1da61acc60381dd160a436a0eec9451286252449c8c2717c1056e85984e9183e1a0c01f90930f461f5c8bc878f02fe1f2c3ca801302b6161c85c8bbd0d12193c3f987f520f22d5c016811303563fdc0ee841b04fa301c61489451272251c871cc2714ed30a658290db1f1a30a44958b970c5627442c889dca1b733444958b970c5642f628889dca1671a0c344908fa11e0d22854d1790045425e1708d4ea12b14444ce4df59b7a15b43d88df486931e541a450938f2a23643d48b810d121a0c17e803f211e0d261a48ad6a11f41f4841c02f02262c0c7fb507d9f42021427580090afe104a83cc68b20ef1fc446c403f8f2a13b4812803f00122b5c84184fca0d31f7c37a8c1ca0c305b433486d31029317e3c287e28a93317c4ec89e50a92272a828c7b30fba1f6c1b78c1c86a7203c1a988248d330d5434c4ff394f63fca5c7cb8f124a30a2135ca2f08bd047e1d883b304d6047a824c78f07f14106180806b011a403a819c0bb004540be0ba82a906ee4182807ca611e92008a803ca61205a008a775c2e90542013c1604bfd919a3bac0b3864b156a17745fe8b711e620ad41ae889f1052134c45c4fdf8fb612042eb4fc580e20bfc7e380a49f7b3eec01882571a861dc27ddcc8d205d3ede3f987dd0fb615ec4e94fa589f602040194eb9854e0b5475c8071046a008a58cccd1163215026d1c35504e6368c1d84f9993023cec4b446a982b21e343c4878f0ede191439c86a91be600ca7c8c7b11aed3e362b685771f0f266c2c8899c9edb41dc8074f658bde32027adc50f13c13cfe4f08505138d1a960f786a49e0b1774360906917192ba63758ae90ee521860c28620824f19f443040cf81ee033c0934eed8d9e1b44414488d8db2223276fc17d0c413ad62f790389bc304ac6f04b8b8d062e2a756d027082d3a4e37d8774981f303c49e85051281389671290b31d5939b60ab81a49c8f01e44f74e1181660c8a480c5fb120137be113820899a7334c4d14d879b0e26d26eec5fb033e1dba6cfca8513fe19ac4f54a858ce22a126c5c3451b15366e2f78f8c9b0f3a9c4d84cd39d4e267a651ca5f0302008a64dc5f70d06112a1c4c3d707ba3f94530823701d20e2264cc5570a812dee32f866b13cd10ee1a1843a9047208c5bd4aab8fbe2aac3ed4c938cbe3ac2638d097137d316e1ed809907ad30e67e8879a980329ec7dd4be9a31225a25ddc04300192ec60c081de952f2a5c3cd4bab9ee2274c7dd4b87948a25d25c2c9fd0bba27ba5b0cc1b0fc52d4e0c28d6496770a2c0bf81e6966f29244bf4b0d8bea05ec3104aff957e008c3f182330c412b761ec91a307b92aae6128e6c9237246c3ef4aa793de25fc5c48966946317bc5178c030c3e401c5184a858cce27b253aca010cca27ba534c6170021) (ReplayFast.packedGroup 6 0x71439e812901e604341ea426985ea3eac1e482691916289467c86f3183e0b6c0798eb903aa0f5408683a8879319f434082f51f561ce40d0876b1f5617dc67c86f3183e352c3268e6309dd09a6340867d19060bd4019873719161ebc5128cf907922cbc06f8f8b175e0aac006845704d1322e33e868105ea3eac3b5c76b18ee1c3a641c2f51f5604a451290070ed631de24284f097c3007c4e98d3c97a31cb42fb801f00421ba43ba84750d662f4435b878517c1305e7f2839f07b52f866c683ea958b27242a889d691931fec54c83d88e5f2b1422c87b50b4e14ec07287370bee322c464872f144a1daa1f5c5f707d52f462fb87b719b10fc61f8800b004212141034bab8f0a33225d1c07100452d063c58b270f0a13dc27d807f010213d480f4a7d88522c0c0049024934f39543a94913829e069244dc66b1361218e3c68ed1108f283c2418fae81b3059c0008e3d057a0364681481d8a1e26ba3cfcfc919051e0e2bb87de849f1fa412787ec8c2719fc34181448b0b0c0444d44d18982153448c43718fe60dc45a8878509a226142bb86d50f5215f61668be089a31fcc323820886e31fcc1b886850dee2d443c58785200218843d38c1d05961f921b8c7f306e222cc20bc2f90f0a1ea21b8c7f311b21fcc1938981131a264438b8383126220844958b97216a193c344895112260dc44b4862b08361e5420b8647130a1b5427b84fd00d2169404244178fe60c9c4c084d70242261c266898d0f2a1e943d486850d1226444a883710a1624dc4238647130642d43c1896886e31fcc19389810bc6263c37687af1f6e000c4b443278f66414455f857d06e21f7a104c50b126d057e24189ce80cb26b47178958808b0db4153815f000e0024022806500d2397c01081a9882613b2032c045035229f4032862902be1fd410482a706da1ecc30984d104b61e547f883a7005e31f47789034808b0a9c193822702be001c53e87f30f2a3fc45ed8417008a39d220bc2a706da1ecc19e881d003a1612032ca7d0fe6082415387951fe2019419385ef224101963ca82a702be3fc4113800714fa1fcc104836d0f66105c30984d100ca0cf42c2881d0bee44822c2c021045616146c74613844e057c0038a7d0fe60a9c1b687b31cbe008400e85851755105e0d4815f0f2a089c53e87f50fe60a9c1b687b31746010c1d18d2f074e0cf401880451dc10c9e0af836d00d22e8c0c28c1f09d5089e0af8009000e012c63b8f0117a243344d388e48353057c00382a706da1ecc43180410352397a0afca7d0fea0824153836d0f660c9c0af82d509a2096c5d783a718fa044456b415f94fa184c193804b044e363c3f887f5054e0db43d982fd0f3e2d0420b801f003a057c3c84b41854e0db43d982351a5e0624764833d16823fa40058155021a007c61283a70d7a00c422e46138c26089c6c787030dda0db41938a7d04121ecc268881d001617d460b817d0f462972309c36d054e089c6c78a7d0f660b546e0879f0c261e42193c2271b1e0c9c55f80711b8218742784327864e089c53e8d8f0fe23a843848ead890a13a2750c71f144939ae0388a24864f089c6c78a7d054e0db4010801d04561c0c75c8fe90f3e42e476a8ff0844f29f43fa8209054e0db43d987d518ee39ac1938c1f0b02089c0fc82d3001a1e7c8368ff118fa448a193cead02a2089c006832701de41e416a85f30f3e1e42193c00d00ea008c16a8e5f09061e8c1934a7d86da1ecc3ef8a7d1d4231de2b6804a94fb0db43d987dd0fbe121c53e82a7000e41e463b802310ce01047885079803a03bc72f4ea186da1ecc3ee87df090e29f41538e6b0456307c0118ead01de054472f4209854e0db43d982ff1d420b4c16a804b00d601847f48227004608243ee84870fbd0826153836d05fe0b540358ea1009601847f482d302a2089c3d987f520da00b41048a25001a17f4011802f0fe21144359874119122d74697506d854e032412d83a7175d3fa6153836d0f663fa47644a7d854e0db43d987dd0fbe29f455f870301ca409c0be881ca0d3263c753898aa0a718648534fc58da6312a71fc37d0fb935463bf829f0542205c6a88e3f10691c4e38991949f273e4c8284f9f8e221ada7c9ca3920d11a7e14e869e9cf315dc73c4f8d803a07f46f34f898f0a1e1c3788f889e6f13a429683f89e33404c7c94ecd895e414a72cc4ed090613aa701c0f10b150cee19d878d066937d656c80710da93686040807f09ea003268ac79709e6044c7474c2385023a3c08990568c8f1e5459041c785522d5c80f81c681430bfc7e2806f0c8e028405287f51845341e3c985ef1a2a1aae7cf864882bf1e3c3c58eb7218e281419e825b0d56057a55cc5cd0baa03ac09c452f95721e6a1f7ca7b01e217f424183ef0a5e008a672c40d09de29ec3124c858f2a13a4275834908123e842d484f6989f2a24626c98d0e2e3c62614ca69179d191e3ca8fc50c8e283c76884830b1122d640a88b4984f36d44c48e2b05fe33023ecc5f70f6e1f6225dc4bb13292d1e2fc83ed168d2f863f88e590f1a1f9437f8ad90dfa01c42778e5f0016104a5b0c9831d9a26525a0c33d066e04346d04b198e220e0a48dcce7132924562a88b1a8e3f01c427546a1937615444d5463f86522d0229cc0310521144689584ec88130d24581802f1f410fd675f91491229)) (q (ReplayFast.packedGroup 6 0xd4e09b87f905ee0ddc55283df195a0a3456c8c1d1a050d4671e835106a60b12691c40512792dd62bb8b7493eb1ebc4fa46ab8d56190a641c2a91905345617d90a69a070ddc67cc7fb0fc933b62938a311b2214f2675d05314fd33264d78bc91339331e2128eb4974b002c2fa8ba4994f102c0114ca19f763ef41484bc38bde2f0a381c70310c1325e33a8da699170bfc5ae4b1587da341a40fc67505d609cc1a28391103e2c520e4c7950391320e3c682a70556331c1034c778be21b946914c7387b20f7c12a8292986f369c4928bc894a7329c25686b4855f1edc2f88dfd17b63514157840d001929065208d4491631fcc3ed43ff90260ffc5154361854e0cf2070c6b5095a1aea020c7b7054e010407085f714a501063db8795054e080c12d833704c6149c02082d906c20b52358c6b50d7a11ec22e436180621edc1538dfd0f2213f40c481d50bfa1ac4010845d19d9010615387b704b61e540208cb72279038607087b70f2a0a9c1b08d2f040a0b643c885fd001a010419c88b100663bc42c643618f6e0432070c7b70f2a0a9c650836105f234bc16a833701360cf41ce80330082038429380c909fa1cbc7664a679d6e0b3472c48399fc21fc42bf8e9c874f1e5421382811fed0ade46788af1072299c15b84e4821b0cf419b810d074d303e1838c8897c326fc2c889bc979715bc0904b2f845613ac6d8915a96533bd47cd46cd8f6e08143664af18e520e5c3f548ad985a3e5435b41ed8bca07b239cc03303463fb439c82648f9316946ea43358bf6068c66e8644862317e421281f9a0ea168c0ab41c7804207e475b833482af415c68a9074812f23b42f78097063219e480080230e6232ca04bc5ef11da025c33e8cb3038e1cc43c6822b004206140ab8d65081a1f2403490df06220b5a3e4c00d03f61f22115cf9d2015055e11588ed012e071c659867d0bde00840c28625002210340ab86d5218e1eea0abc0210f1a23b4659806909ce00343e4815703e622b421384c9159b00cc556c5a51886252e08285ce915b1e5c83a8bf9205508ae4768097038e1e342f786170c321dbc2748c3700d23834243822b0f92003480f83f920ea12ac23047c982c218f482b8e8d20e9025e2f788ed1966071c3c687310ed629fc3b78069012d1dbe2758c011c191dae310861f030a2b32398c071096315e4275409791da071c3c68797196617bc04b800d02fa360c59f840f0962190c3228427033e068c01984c90622169464b812f09ce173a258ccdd17f21cfc2589074812f17bc005840d012d071e3cb85ef1eca2f340e346498e2a251a254cc0f22990b26254803283ab08d40c441d385023a3a0e3c1c7115903ce3c9868305ea1eaa065c78905a5026e1cf833680c30bd41bb864912960b2403086f3144a1bd43d7813117c201ac6e782db1f160a9c155800d0e621f54079809b07aa3e5c08683a90196116c03d409b850607540e9876b0216026a398c3df07b20a0c0ea81d318e61daa164c37705ea0a3c3fc8ad9154a03ac398406185ea0ddc09d80611f5638e416a8f8b14da40fc1558e89203e412204bc797203e190c83d91b080c304ec324806b157e40fc030902f001a025c3e482f512960ddc1648797203e0fe423d904109f90b2603082f505922c2c1698ea921221e2480f8e450b1a2b92164c2c91901025e324837705ea1dbc33e8c25155a1e341538afb090e401c011828907be0f5c04b812b21222b9405d4aad8ede19f417a864912960ddc59782d300c208d40ba800d0e1229b4242901f07f1252e3c785f90bf6418c597476f8c920bd44a5823503061c247f784870ede1e2c57d494b86ee0bd416d82d300d61e3457d848700460a240f3809707bd1dbe1bb82f5046a060c3b78709090e32923b7c94b155a0f5c14181c50c8a1dbc39f4aad820e4244527494b87be0f640e28ea90c89192609d864911db318c4a5850b139122b63cb82a9203e13f23b5c5f70066097457846498f261a0c3fa8aac827704ec320c1e30793121432442698d020a3c0ef41e385ea33ac53090a882770bd415482ab027600340f18269079210342428a43200e01bc1648640879309a409d81e305ea2f2c382828f0792121c277806f059245aa1e4c2690276078c5e5870514860bd4803802300de004c59d42698276078c15582a9001a1e3417a8abb04d22f2c61286490e12401c11a806f07921c22134c2f5081a12146128709200e08d4037864082771e343c482f50d0219f409d84851cc61dac1348c25200e01bc2dc42699cd609a23b5c67d090a104c340870516de249c134863900de004c05d413b8276192624384e8827719f434082ab054e0aa417a8a610c921c146128709001a401c144806f002602ec31e90490276118445684e8827700bc84883d507ae1fec09d464994c20aac154878905ea09a4038806f144a008c00982890176068431e800d11da412422b803309d2162409783d50b1b045427b41e384d20b241548071144a01bc03482f5001a19040f1858c8c8312142c6c0230793004c59441e38f1217dc225802108f63a0c1fc86410026078a134c5f704d219243c4844b07923ed42c6464985ea0b547a58a7b18ed163617a8fab22763d2c387872d1d050f2613482f51f5617dc3d786ed144a33e43798c1f165e0b6c6a58f8b1d720aac0068e7709de0fb42c686490e6e) (q (ReplayFast.packedGroup 6 0x342484c87a4810b021403c80750e0a0f2c327801100ea2f3c3b290b1055613a42a387c1123a247c48b8b9711ee2a248588b051a622df44f982579882095c54743cb879601d41b842ab80ea1d9485882aa879701e42b187950b3a3cd45498e1686e31e5446c87ab064b0c0c40542ab93de01d41558a0113ee194486c8e5d1cc224b2155c075140227dc32890d90b1e3fdc20d88ab172e23d45be42578b1e106c7fb41e59b86182a0c6c93712d20b844c1408580f2024c6078cc30b3a158c70b40838102387a03cc079060e021203cc1210f2601e461a804b02420aac03c86830f2601d45378b91064a380203cc1e500f20024003807521620aac09086830f26012c12b859d15b60ccc009808317060e84019878b0342075c194826503c21c440c68021003a117c6b785471f5242d458d425780ea42c4025899111a62e44700891d123e233c47b8c710982199c3a78dff0a0e19220f2c303010b32240904079824201e400584ff0d061e4c80f84b523560f2a03cc12109fe1a0c3c9800d1bba067c322873f005a021403a81210d061e4c6ee819f0c8a1cfc12b87110556012c0098ded03ca078416e830302c630244c285331322234c03c8536810b04843c9808515b50aae049812084bb1e3c113c2a9055501d611380750ace097485d40798e2a01e47538a912181097611381210f260dc454a837100ea2374113812104ba0df421b878f18ba13fa21bc07511ba09741be822702421e4c1b887b1195e1e4424d8e89086e446480f90750a5a412221bc67b0e05097603a8567008a089c090804b181e09721b8c0750ace089c0258045060a0c1c17f825da16a388412e41dd89f62b7c04e4075808a089c090879300961ec403a81dd0fe637343d48b21060a2aaa0eec075044e048402587b1181e077433d85ef1eca43847ab8a5d02a610e20eec227009601d46e580450242303c1b89085086e07744c24437a16a232c54486c683bb334c6c38c71166a1c5475381dc86e3089c7d3425d934626744d2899712a61c543638925192d077661b895c82bb41a44c840938f263aba03ac0750fe6089c1e340758126089c090879300ea19ec5cc87a706e20c2203ac045044e04843c980750012024c02587b115563a245c587db0fbe08dc53691590936240416e8c210b1e1afc1a0815d166a42d42ec898503ba27ac57b881083bb261485a90cb199e2bdc49881dd18e220845b989368127089c090804b0f621fd455e87df15f62a64525815d21a501d6113812100ea024c12e800b09fe19ec3c98f5102a6297212ec67b09fe1e4c3d8800d1be614ec21281d28127011403a87b10126309460287e2812701d411381210f26012c3d8809304ba1ccc006425d80ea089c090804b01261e4c2fd8f5080eb011411381210f2601d412e844f001a17ec3d8847b0fc6012c57a8c1b1d123d4203ac7b108f61f6c3d18227024219ec34187e311622bd43c984371ee20dfc22780751d1224047a8447b808a089c09087930f6211ec12e86830cf61c2461282370fbe1fcc3d1846b0fea10de0228227009610da12ec25d0fc2135413544b5884a32c212ec4ad0e7e42ac01684ff04b90cbe076823305a20e02113c22721723e446de4227931e1ec42b684b5044e01142749043017a2d64021832f13152d662078abf1fc5208e33a82730d82208c69b4ab98fe60c9a538c5032139285e16f8a2306aa418448e49cf98123de47108f59151925ee017812f0b4a3ec24bad04b079a380c80a46db912e38721abc6db06ae2cb249cc935028a24e24a2c429094600bc55c48f98f4a356c3d44533930a285c2998a0113fa391c4f245338a6602da3f8c97b1a9625d234fc4f709fa044c65f85ab09561aca2bec6891e6a004c7b14417816a31f419c811109f10f2e5fc873f005e2faa1b8c6890f2a0e1c4c480430d123cd46a342ab8556407c35541dd8bde17dc6c3415f8f6e446a092c9bb135632644d740e3808a04943d44045808a0f2c1b840459b96011483b867f0fe2077407189c31fea1e144a287a90afa42f2022c1dd008a41dc327815f0fe20dc47fa87850f5e105c85a898f14ee106c2dc44178fe2105c7fa437181c626120eec0e3130a41dc33f815f03b9038e1048dcb01c641dc33f837109ae119407187f10c8d08be285894481c741dc33f898d1306057c117898b20ee23e4071868b12a225a46958e9f0d3e260247cc0e311f213344c348f9930a23e41e5c3cb02be1fc43ca86470f5208bc2c78ad709ee024427584ed0afe398a1e5c7950fe241dc33f815f0c9e0f2c47c81dd1fea1ebc85a85b90836263453b898e8afb057c2bb857d0da916e627b84fd0b72044c7d084ec91f31fc455d878519fa41dc33f815f17ea0772117c15f131641dc34588f9045e260247cce9f07960f1a071d0770cfe1fc407181208ebb2d642bb875d0da920e6104898487971fc43d9883916b108be4c1896914e225420e8c969131623e44a8415f8fe21a1437b89cf02be1e1c3c587a70fb61f74078822f0796008c241847f181a0744893415f8dee1a143f8861f1e9e057c3ed49cf8dee1a143f8877b139e1a143f88d58939f2d547a789ce84c3098412987729a973a9c4b748a7892e07bc43688a70056166422240eb9f62007c0758f7a9a7b04dc40183de8e1b121c11a8c790e0e1c32697c40d0c490de660e83791f01) (ReplayFast.packedGroup 6 0x25ba084c995230a200458d85470a6503ae37689950dda1b9432d80e900ce031435f8e2101d604243f68929125a2ad447b8989189627542f489d08213019c53f8795177a185c1578f8681d715243e08917151234ac3f640e9898210fc85d80e91566140a074c43f09820e3428180c500ce1bc453f86ef0dda1b9435f85f10c2e03a43db8fe501d604d4371829304a22004740853281d71edc7f280eb0dc6037c0948339146a28dc10186ad0066108482440eb8f6e0a4c68d8251006200b419b86bd0b562d5c46a40e9871a183c0748a33026a1b8c1498031099203ac2eb858f0a8e0422074c60f0682380c074826707ba0b7424d8549139e265224dc9750bae12942e842678cb6099c14980310992175c39d917d165a265221fc6e50cb60054260838d0a0603143788a7f0dde1bb435f899102620c1424d85b30c1e0e241ec8267068203b421f873b165a43e2307c801146516ce1828fe507aa31cc14982510f3a0cec5028f828937126c28144c18a061bb403380c514fe1bbc37286bf0a6e13044ca88bf122e2a2469580c089831b943778a7f0a0614dc1c680670dda1afc2f887b71fca30fc2604537900215e4299c1351a51130632d84c1140227dc4ec8cbb13ca16445db44c18cb626444c484c10a8e1e5431a8db1001913062608fb91231140e37686bf0dca031419244a9932a260c4c8896912a22d3c4c64325932226544b4898d13061c5c6188950856315e459742559952260a0b0c17d02c107265e68cb7001903162f880c50f6e0722062ca7f0dde0314038825505f2298416d861d17790426084899484ab031453f86ed0dca1cc440588d90c2e2ef2062c7950dda019c37286bf064a42d4158864f0d12265406280f104aa11962a8898485630cf415887aa867b0bf46434325864a1bb44ca43258dde298417c87950dda019c3788a7f0dca1afc8a286890c3233ac16d80e718e620042a487c1122e2a24060846517c10ac617c90b5132a031407889850aa227544ac865d04ab27544ac899b135a1c5c5c740f18d72270a062d187163502161ef825507b1019e53f833d00ce021419283c717961c7a042c0670dda1b9419e80c50de229fc37786bf05620c944c980f10f12140c3e08917151202142548dcf132226241c185051891140e2a3871f097503c663387b50be203c45e68532864b019c06286f106490ac6376833d13ca280c1588e08864b1ed42f8832508b641ac212904f0f4201ea192c7b50be21e5c5808b5b1d0d0ac603386f114fe02167e4871e80cf0c942f88537010a1bc40628fc90f6a29fc3c9867b0f221aa403382b0864b031419e8503133a0c947104503810a29fc25c80c50dca0c9449c851321450c9637880851f9214dc06287b50dde1bb42f88b6f064a1aa40bb819f02c21ab48b043258de2031404280f11f9229fc006806780ce13aa042c5b313261afc37286ed018a0cf404285370a060c9484e850712710c96376833d0dca14dc64483251b99140e4ce897313ca25044df80591d7e0b745ae4085867a03140428a63010a1b940628a70810b16cc19e86e50a0602144f145038dca140c04289c88b670cf463345378dda1b9419e80c514fe1bbc29b860f1e7e1e642548a3f21a219643cc88050d7e16cc324838d0c8e0c0471090d72139192638b87eb163624a43b08ab51e76386c52645b38e2e196424687c3185e245c54487e90b663322323c6bf02620e241ec826706822cb2307c4b9196914de53f860f097214da307c33d0de214dc7e48c85196514de09089928a672d6c006433d8de236443da8a7f0dde1b942ce919b067911260bb9180867b14fc26480df0b9d03c63da845b081a1e7a062c0c501e2012a062c0c50b3a03c47098c6701e329fc05e87b50de23f242a1845b0d5a28dc19e8e2308e5031653f80bd0f6a031436680f10a7d03163da8a7f017a2a7c51b86f10dda2ca4062800d14f603bc89b40c596521ee422c854501ca03140118449001914b633b896289bb1df43e084dd0c0913fe1bb80610fb9095612a900489ab0a9c5ec44b980da4132050c0150142191a24dc305187911ee6e889271cfe1aca227c58908f2121c359869f231a374a1f3c5250a4603441f18a2686df1ecc69d836f14720f9a013c025004e1caa21bc0750ada36f403689f487971e4c781407f80fe13fa050c2ff1da202842e58bac818f0c143c987ab05562d7454a808309721ee458e911b203e031c5b18f370f42004478c8704874b2bcc15e42ab89fe18cc03f9056811f002c2128d06810b1e5475d8121010602143978c9b006501e6021837080e704843d580750f5230a4342880b00f226240908a6909d213b45de898f0d0a2c140908fc90a8e193c03a844f055610dc46d8233045a24b41d287eb0b1e0e340478e310dc60f2c039444f8d0a193c4fb89f31a5a1b0c48c44378d0a2c14534864f00ea0aac46d892d074a1fac2c7838d011e38c43dc83631e9a01cc00685f30c4a08c437183cb811a2b5a155c075132a2a3c20d82ab13221b0c5d442ab8b1e3fda03cc1210f5629a42748fc909da01d43d480790d0a202c327806906e60614582860f05a62c2c31282a9011e264435f800d0b1e3cdc667841b125624b45cb88f713121d3c6988a8f1a5901e60908c2900f21ff43474079810a1a2c3fe87ad00f20214345830705fa2f8c5e785630ffa)))) (q (q (ReplayFast.packedGroup 6 0x1e5459081b5130642d434187f31302193c4c880870b5a262c4a88b61132a261413988150da610145d9891d122e248c38d871d119e22144108605076a1dfc067831e80131e54004805b02661fcc3d4916d0556026405f89690c26260205fc7f320a202fc3d9903f1f26446c212907519ea0fe42d1846081331fcc3ca86d50aee02642eb829709d104ce004805b036a04cc341914e8267016c004864f132226544c5898312a225a43698f2880b71e541c3899500122acc3ca83870f563cd402d813313162cd448a8982826742c48a780958f6e0c442fb911a80b70b744c8898121f2016c6ec86d31ae9016e48e887b169900264c887951d76002455983870f4a016c2f781f90622109c35280950266151c2de8f9d09f6020466f8033161a05ec0d186bf1dee2f5c4c090b50e22069c1288b1b137509464a890b504a226520d3c96d129e25fc33a87c682671e541c387ab0bde0c440fc842705ba2acc75d84eb034e013403680630b4a08ac0198b0d02f6068c35f83351dee2f5c14d89810e2204cc4b6894f0cea2e3a099c3f51329025600487950f563aec02d85ef062207e421386a5012a1e941c38ab3002a10e452e88c702f6053c0a9829917ae1e440998aad149e1ce43dd81a70b8a13cc04e8f2718a603b419d41a78f2a457c27d41338bde29740a9879102f6160c5a484fb1756187c31d87390e1502563ca859d15b6025404885cf17c636445a4915280b71e541c38ab31c16196c02d83250d7e42342f887b71ae1016e157908d095100263ca8ebb1322193c33d80090fe62004493805b0cf625a43ca8983132a382c1aa8f6112a226340b0898f0be203145ed8db1081a0a6c2a3872b0c49016e33d89950f2a0c94705908d018a2f6c1f0829b12d21b64090898312a2261c4c283551ec2154454683a500b601546bc40098cf61e5475d80151af6128c27d84fd1cea163c2d18ed3160610a40058925001204cc2df81a70c4a28f411987e5064a382c66b908c834f1afc55f8324801319ec3278991013a175c2a380ef001215dc7ce8e0b034e249e35f84a8834f19ec3278cd7132a0c2c49484a9156a069a492c4c90902008451e44a38f2a1ea404a89250b1e3ec42ea84a31fed24964b48d7b13221e5475d87a90122382c55c867b0c9e18043ca898312a226344ca871702c20d54060898f208a24ac4948bdb018a151c43d8b97156a0a6c1f084eb130a37c478349198aaa20a20b0c6c302c1235e0118f9d0b9a11f4274481b88ca261a31dc2630c7520563698ef8901f02647ef46a596aa132232ac55115950e2e1c58968877305144b6424199ce262c4c782410ffe2b8c4c6865507710ffe64a89508483262c4c787df19ce246449282410612309c1dcc98d0bba0ee41f1c8d71252095a1dcc8cd156a181481d87c08483249416e891913061f7c49b898f13161d1467381ad0d160bf44b4824115362622120c3550bba048c40d8a21123a247c49188cf10f6205447188210c0a123c0b38c9d1e4a0ee443888730482219440783ff07c62dac35249258fbe24dc3ca87a90ffa0a5248cc98b0fbe24dc32a898d1b6a0a5248ac30705fe24523efc98b19ce1f7c182830705fe260c4a889690cde3ca23efc98b19ce38ac4c686550fbe260c89480a1122b2544794896892030e548aa48dd9dc61f1246ac5470a0313ac2748409069214047fb48d3803e13142418752917f1e545fa48b18aaa31b2455c5470a5d1d0e3b98c8d0e8520462ba84ea900b0a347ce407f8f2e415c27b808100fe074a3fac47f098d1f8621284270f2e36823efc7ff1af51e9e5458aa882171e9c08580068f4f2cf408580c88f3f2be43938da88f3b1fdc73c47998f5e2aea3b0c67d00911d3e3938a808e7f0fac5748d8c8e77166478e4733826e200c2c2472f86aa36e2395c16307491c7e16781850c3a1bc67ce84f08dc718843b5818502fa0ac20bccbcf1f3a1eec0bc81fb21351b5e59184e90e621d4c14bc47d052508e60fd82392136094c14b46cd8d0a29ba35cc5f300191ab669d8ff31bad056e3ca804522523c3c61a868b031a29bc0ad46a989721ec403a84370ada42e46de9161144a0cbc00887191ba11a7e264802f094a463a32ec7b510ad194624e82431061192674482d882d7199c36b816b1b11191e3f28181183918d669a8edd1459186638e83930fd5183e1718a11156e288a2f4cfc51349174e2c784f3215a1fa21ffcd950c0e18140b383fe8b6718cc778453794fe1daa281c78b00da2afc30f840f081a126e24d802289a304bc2e944c18daa15dc0368db1157e08ac24dcb0d00c510fe61184f6866f044c809432d89d636c403142eb8b1e251427b42ad8d861c5426842938992128c2d184f684cf15d47ce85bd0b7e45c208fc2eb023d094616f8da2845f1e640d841c780162d1a0b0c65d065904a6154816082130ab40e340bf98b201d2034cd7d00e90036034800c817302e40064077817e003202fc05f0019018e031800c808f011c0064035806a0032004c00900ed032600480c8800f001c06440eb927a24fc6dc894c81d315e427580e71a51031651b8bda80f303a434480c514fe1b9479a803f069201e42bc84eb08123e842d28ff681d303a428186ed00ce03143788a7f0dde1b9435f80eb132a14dc09a88010252051408489c313423f946398305045d04a64b88d9d122a) (ReplayFast.packedGroup 6 0xeac3de83130f2619fc2fb872d07d61a6c35b8de5115a00845e8847504a61dc414887fd02b61522075c3ab10f22ad41a5829d09ae36cc0a68db901d604843da85f7064903ae43c8ab506961ef403289cd0ece03aa00dc5b30e8a2ad45b288870722422c0698a2108e21afc14e8de310f20d2c3de82e114d60afc416816311ce1b8434b8ce71ac6006c26b84df024233dc078401b956a28842d98745053a221c1c88de316ca11c484580d310f20b8441688e70dc229ac82e869d10b6050c0b981ad003622ec55a8b65110e0e4484580d3144211c414e8005113e16b428e856085c33d8455a8b6514421afc2d984bb05c2151c14e887906960c4c34589370ece26144c58989118a1b5c4c344bb85c21ef426b8f61126e1d9c25d45b3956a2d9444383912116034c510847120ba0a746f18879069616cc01b882d1052209442d886d1086212c4c88a230e262ffc170805d0caa137c05980251b5a227a389c14302e62d94069839105660c4c0d6917d114234840448895004a1c7454480b30a361fba2d9c2bf05860b7c0a18991105a288c2d9470b8bb61c0e28e889e8daf13ac35cc04d0586058c7fe86270f1617c46bb46038d061d9c58989910da63762028c60300a11ab65bc8b648c931554297463d8ff633fa319c287100604dc69e83dd14f62b1a308c6110b5d18361a2852e80931a0402445c58fca3a640388abe8b7f1ebc35642a3854620da1f7c4eb09da0fbc20945b390b605ca2d7c06309d9160e00585ff081113ce119874a870b17c43da8ffd1eda1e543c88153177636f4276880b00221e9216ac3850d650b262f887190dda231c30f8a530d750106533804082bf13ac274806d144a2fc209ec06f05a902962fb87af1b961e541b7815f1bfa10947fb84fd0d56044c3d1813d05920294682806d144912a62fb815e812313a427580910691128e5fb88bf007d04263ca8ff709fa044c0844439898a10e2242cc570e8111ce03184ea88cf04bc60b44398aea1d4a20ac8011c41102635a86bb095a11721faccdd0e810eb62fc85fb0019046e1ca811b2039038e3f987a90aee1ecc1d6878301c613c44078fe087cb018c04e43e186863fe21e6c3e5131d0ed64d6854d13750e8e133860d09d90e863ca8ff709fa169488f408f8cf6023a198c67b1a21063e3ca85f716023a24113845b084a063c82443258e5a1ad216dc7151d8d02161bb808505a50b5614b818508e613b416a840d1d110a5e16b829705b50bf602e800115390a6638d859717c90a5e3c78ce51d1109961328251983e0df4128426584ca2afc038837f09de1874206864884cb099427442678bea1ae2132c4eb00de24ec038840f081a3dc44e980231d121e2c3f281850e060b4c3d18515137109462c08c1f157e061412882d90f1e34bc7444251983e06142c08abf09ce189423386b88473254464b898283ff00843808f52839f17ec3c841b58a2a24d20bcc92b15a642ba099c18103c1042e02d80bf021604cc2de85750af22b5c7fb82111cc613b2099c0bf02161fcc400805b00261e5427484eb009a342409983ed0826007c01085af06623d1c8b38ad706922abc2c7900d02f21a0c64d81a1031a42c40f08de911260cec4c08c09199e24ac494887b156a37644bf8d4f137505e6274813307da13ac02d80bf0826007c7a391670692042c59a880115ae163c3ca84e907da1fcc18487ab0c66382c27483fb02f104ce02d84eb0f2a3fdc27e85a51f41042e02d879502663fdc27e85a502163e8440841a99e463d1c8b441339cd21e543d488d90c9e02fc02d813307f60fb46c28e63081239fc00f8021208e11f4341863311ae1d4c2c783cd0fca382c0bcc15f02f1069e5008d5513f905e6858898b199639344654133809a1e543d482dd11b202fc02d803f179e13a45de8683084e18dc31984250aea3e742bb8f47061211748b38bbb12f62b5c3c8803304ce26043dd81f70d6e1afc87c8ebf12d102fe02d8795017e23643d486d705fa15d47ce85770d1e042c7318633084a18f42768e89001a0b3c3c8872502f1042e3ca8ff709fa1694084cfa1223e06a205fc05b0f2a02fc7fb84fd0b4a16f47d084ea817f1fcc8a78795017e1eac18884271d12042427484eb08260b3c006847d066a2b34839410986223a243ca8a930f560b743f987311646016c2b185bd0aea3e7456b8413021613b416682cf001a3e8c83983a30212260485a87bb04721afc4c1899121d626545b08ec11df102fe02d80bf204613b42748bcf0e622b5c08587f30f2a3e8c01783a30b66453c7ce87f3084a18f4744800d213e04240bc40bf8c9e1fcc3ca8b2300b60fec73183ed004215d423e84851d1213ac5f9800d017e163c2d185a50b6610a4019909f0d0618dc31e8299026613540ff81cf216209940b1838d217d04ce1d087390f7502fe398879516462b5c58485ce80b71e540048b2105fe016c7688a0f00de172c2de85751f06105202dc0090f2a2c843f981b51322016c6458121017e3ee44ca838312522ad44c28b611b72261a05fcc8b0f2a3aec59087f31322048406780bf1329033e153879517b502fe40d8099930625444c6898f07823b6c389405b80121e5459087f3132a0264004805b1322262c4c2804b017e15444c340bf8da61f0448e88cf0fb241a202dc05b01331e540048b210fe6453a02dc00921c2)) (q (ReplayFast.packedGroup 6 0x1f142388039043e21e414e82e900ae144c45c42538dca094a172c01b132616b443c8ab506961f1402e9189045f31a410ac29d00722ad41a587c51e7611c4032889f043e16b443c82bf09be0a4445c405d80722ad479d821f06961f142388125110e21e414e8eab045e0b9c84582bf18d223a410a84df00b90a4601c8ab51e76087c1a587c508e203c448c41e9826e013c69e405d8a3a22e2027c4c3191a1de46478a7b0eb100e643c829d06960b0c5ff8125110e2ad479d87c508e2036c02786010072017440c88e910a2211402a82e9113e1a7418e832301fa00dc0f480b2842b2ad479d801b110e0a7444f81b10d3a417202ec879053a0d2c1618ab50f8a138c02e408b8566022c677405d90f20a741a582c3110e2ad479d8215064600dc6f180fd071a1f1406d815b17fe0acc02a8a1905d233bc02e883f109602cc541808b9312260c399918880ab006c4c9403990f20a741a582c3156a1f1406d85471e7601345ff801b110e137c01c808b042a378c19180fd0a3a02cc427884300a9022e01c84df01b6151c238804d1032211402ac05d05d236da027c879053a0d2c1618ab50f8a036c5ff804f09be00e402a808b00b9015655a834b0f8a3cec2388887053a20fc422884b103208546f1832307321474059404f90f20a741a582c3156a1f1406d8f3b08e22ffc00d889f00aa0ba402789ed178a442202ac29d156a3cec673869710f20d2c1618055131507a66dc805c80ab2ad41a587c501b63cec2388887053a1d242158819105a2144422886d05fa07c42a8805482b72644092c88710f22ad41a5829d1e761f146308d1d08e2049426b815b0aaa07a45ff82c3103220b4422886d01160bf20f4c15b110e2ad41a5874518c234743e28f3b08e21554416886d03d2147442d829d113e000c028415b824a135c55a834b0f8a3cec2388d1d10f20acc0ad8291035a0b9c7108c6905c316b445c429182b60a4455a8f3b0da60d2c3e28d1d18c2221c17042538be23ff20adc31305662ad400d87451e761afc369834b0f8a151c09284d710f20a744eb89ed21461d8435c8db6824b2ad400d82e50e8a2724712886510963ba40ad834b0f8a3cec4438879053a000c092825305850b960ad8ab50e8a3cec3698d1d069631843e288870522000c170c12501a639ec0f481431b5621a2092cab51e761b4c1a587c508e234746308887053a2064416806510a2216c436889f02e607a401d81432325015655a8ee906961f1479d8887053a137c02a889f016603f40924291956a0d2c3e28f3b08e23474630888710f20a745ff82c305d2036c40c882d10a2211443682fd04a7137c02a889f024a0e5c1cc8dad1c21049682e908b024a36b20adcab50696006c3a287c51e7611c468e8c61110e21e414e85171b7215545628819105a20a4422886d000603c45ff82c305d20bf2078cab506961f142aa8f3b08e2221c14e80f102b50226044905c83d30d2c14e831f1cf6091c044415b80ca227a055cab506963cec3e285551dda11c4443834b053a02ac078889e815717ac36880aa80b31a1c14780590c4d02ae4438d530d3a02aa078c51d09a6050c73d40ab81560c8a032c21f2022014202cc40f0291006e43c8ab506960a7402c8dc900ca006c4008b1e803703c402c801b10f22ad41a582b3136e3cec3e28c610da61afc2a389b5136236c42f8815b028a1a24310818d02ee11ca0adc2b314d6058c3108689077103c600d80f1130505363fe868b11b103c603280590ffa21e41a5829d056632546bd80f114d60afc0b1804d169a1a1436687870962297a078c2b307162542032c98900ca006c4438ab506961ef414e8c6f1e761f1435f84710a8e03c43008685029a058c10f8621181a31dc416878b10b600140d68c9502e60ed40a18dc72085053603280f10d0a0d2c43c8bff05ba30f2078c98b156a0d2c3e2854700ca016443c829d01e2006c0b683ff1305019655a8065168a2642092c025016503c649782c280cb262c3de80050d120dc202ccab500b201946d9898881d71ed419888571ff9019602c812500ca04843c98ab506961ef418989bf1e761afc0758601168a1b244e385f70e5a1ed43ff867f0e7e30b2075cab506963cec35f812110f20c4c4e083310cf617bc310816317fe0b741e587ff0cba443202cc12500ca048402c80eb1cce2702075c059024a01940908879156a2d144e3867f1626325449e80eb05ca255a02cc12500ca048455a80f1168a21e402c88011ae619fc4c840f1824a0194090887900b220041e5898a80b30d2c14e82dd06060c1453582bf01d6058c02c80f1128504960328121003621e455a834b0f7a0a741598313024a26ac0a68b45136e19fc3fe87ad05ba0afc481805912aa180c49d414d824218a455a834b062626c46b085ef1b6a26dc79d8c610d7e26d4198865d0c4103c633d85ef167e29740058b1481d70d2c14e82bf14d60acc4818d011a6501964c38985156a0d2c6dc401b910e2ad414e8a2107222d9435f905d211607a42d9801b0c02339c07580f100ca270c09085db0e0626f2032c391110e2ad4510801b0c02339c03287b5053a362c84580a716ca151c2a1860111fd019614e8ab516ca288435f8887072241740f485b30036180467380f121160eac0a6860110f20a74159831300ca1c2c29a414d8b660c4c0ad40f18722) (q (ReplayFast.packedGroup 6 0x994362426d867224ec3628601008a042a001c33912760114001826d0c02142c08589aa84db24ec4d886c50fe61e541c385770fca185c2744003930225b40228795183609b44d883870d12000c4aa426d867224ec300850b067226ac13684eb01da3c8c47e4339808a016a03bc0770671108639d824f1435105618289810566105430987ac8213042425143c58f2a1e4451b840d0cf6108403383c4834723643ca87ab002616f42d185a50a0200cc0eb8329034604a41848fff0891096612c8e6c85530aa477f4583963a1e542f7867b148112162a98824870b019c1c244098f5e07f466b8f8d08123e5422b858509ee41d43c4848483f715fc60f856d0f5e07ec2c142e785ce18e206fc09d01be44c233ad01b0f35197641484d3113d18e6336816d152d119e1aa82c50fa2013430483fb0d59113e85084c3098a119c01941a58c72069216ac3f305a910862f8867b0f2a03143db8db1081a113c07784ec85ab108416a45318cea1b042988d36833320d442e819880cb19e403246559c6a3e8a0ffc01f081e07fc7a384ee8c9b19444124647953233e2313cdf516e912be2578fa2874f0e9c0cf81a11ca200cc7bf8ad68c4323d44788b971512095a301d083069104262418e63021117ae17f813c8b671b044d84585993e16aa2b0c06f183e1f5c2ad41cf8552073a2adc2fb2059155e00684ea8a9f1f548d68a248a930c243d5453986ee3432244d11d091113fe1bb806109fe1f943c6857f03c514d633389908a3b229450d4513884a344a271c06f05f6060c14b44dfa24e052429c84c6892b1e54366446989f63cbc108442d8f2a0cf2099c231026508b600e8e93045a297a1e5c07104ce4314011423f865e1892089c11316ad084e11a8189801606220d9c5ff0d75051e32c81b30bc61c5c1098b8d028e238446f8b9711e610b2109c659125624b45cb88f7085906ce2f18717214a1fa44958929172e237c31584951999051e32c823f0796040441a885d14361c5c66691970426247448f8b9715a623dc5b4879b0ea2051c0d9819884271f0c3e080dd042611a451543cb8cb21c5c3f58a77125a23dc2a7423f8bc61c5c11f892d0d8e395c12383cb233108fe38b88f711b61d4411f8b6889771c5c487890711ee2a2472b8750896341d42138fb0890f17cc2fa906288f33adc12d447381ba22e2228cce70f810ffe3dc840d018a410a1e7c6d10d9e20921e5cc3b11e50ee66778992876b337c27d43a18f123b445bf8846859b0b4416681e687173e74756802284fb01a4354827c86eb19ac33b895c86e319ac73243378d6e11e445643319f3a2e8c73e432589d2234c20941a5834a1e8473641a58d7a12ac2d586b1005a002c0d2412b8256020404f4323822a2eaa042c377010a31cc191878d1c7d0c8e1ef823118e50bf62d18ed685e7456c80142e58756202a170c2f50d0e060c14781e71b060dd452f85f3206e418c00942b18bea17cc2d740b5840a07f403b80b508a2008a148c02d021909d61bb87dc84a7188c1f68a5c837b200c1ed8779025e06f2117c6f715322dd210ac28f11661bdc577878b1532191c31041bd898600ca0adc5750489049613384ee81fb099c31140b98172008a078d00300da08aa069c547090e2f0479040b38d0e2bba055c06f1e8205fc8014089884a0e82043c137175901963728e0f0bee1cb435a8c2d0d6e1e1423b8f950d3501762fb84250c9a13dc19b84fc80b3395c13a40578be2218202ac00105ce06f2024ce8903c500ee17b8d3c80730a2401140258c3e1884207817703020ac401140058e0e1bec8d440018002015455a834b004a1f1443c82b31e7a33c4002805d045d000655a834b003600943e28879035a00045068c6880032ad479d834b0f8a11c401c821f110e0a7440c806510a20002012c1250076012401c8887156a0d2c79d87c5043e11c402b805920ba050c01281ad02da23a434e8039156a3cec1a587c508e2087c412829d056602ac44f8e211abe0b82012cab51e760d2c3e284710072087c414829d00ca03c4012889e80b300e455a8f3b06961f14238821f009200ec02b88191106211400d8087075621e414e81b100ca0bcc15f889f09be1d5202bc01b024a27fc443887906961ef414e82b3062603342ad80d318d2278c18f82dd100604dc1c68adc80770eac4438879156a0d2c14e87c502b600ec2ad80d318d20c7c1c6808a80772ad479d834b0f8a11c401c821f110e0a7440c885100ae00140d680650003227c14880250002050c18e8323073202ca012c039156a3cec10f834b0f8a11c4416886d1052216440c8851110e0a740b98b7103e200ec059802501fa022202bc039156a3cec1a587c508e2087c412815b0092221c14e82b30b5a200c09b805d00ca085444f8cef0b0a0e3482e908b028614746af88b88093049400d804913fe252400182910a1a015a024c2e500aa00140d68049052224fc28989cc80930b9400d8055000a0a3c55a834b0f8a151c79d86bf0072058c28b804905fa189c198832504a60164206840f0c42358c009878b0bea07840f39043079e06ac88b825921f50bf628b8055156a0d2c17287c505fa0c94198c5570a1a2502192c05712790bf655a8f3b19ce1a5c28b805506961f142388039043e221c43c829d09ae462415f8c69103220b4422886d05fa015e55a8f3b0696) (ReplayFast.packedGroup 6 0x1ff44c88a171316006c04c898080130bfc0588009060a003c05887950ed9003e3ca87a5070e01d413e800e80eb15b403a400f8f2a1e9402282ff12d20c144c1830712a2262c164854f01d61e543d287d7068201144c8830712a219a417f896902da0e1c182898305ba13ac274804d07f60b1474b887d113224ac4688ac91c3a003c4c040eb8f2a0e1c695898705fe25a41828983060e2544022898b05921ebc4c8866902da262416e87e3183e07ec0c582df131a313407585db125226045cf81fd0536122408642df8f5e1f8c0fd857f183e1e5402283870bee1e442048f57082616ba164c991131e0f34417427d8f2a34ac05889910f4a0c144c4830705fe07443e582c9079a08e472688f083a336c427584e900c601b4281840f0bea2bfa0cec7950f4a0c1425c84eb09d201d440580831b621c1c207849a8107020c4c5407589d60c1c18282ff05ba1e5402287b100ea10dc2a78341033a018c6fe8c0904fa0e1457081d082cb000c6d240eb808a26448708bc712d1003e4c18045132209cc4c38989189a06b43348d370386263c00780a4816301144ca912912a2261c3ca8f330f561e944c182dd05fe1ff44b489891a561534075891d122e21ec544886f05be02c40b6898a816305940b18045132a260c63b898f061617bc6b18a5f0d7e03341aa8f6b09161c8c05842df86aa0e9457582c50f020a7c29285230916034424c80b0810701144ca8f3313061e543d582ff12d20d543d287fd13120b74894895102da19bc45a86df0dba020c4c38d2b0a9a03ac1d2891d122e1e0414f82a110f63a5c43783e70589020e0228995009626143ca87ab05ba3ccc4c182ff12d20d543d2912912a219bc0b688b50d7e180412087fd0f6a38844c080831bfa3f641658a290c210b2e10181fd12090abe30087bd0e8a453c4c18cc10096261460780a112a2285c4b442718bee1352136c4c3098a200c4608a61154a041c09a8ae52065095e1ac8afc81e7060c7d986231d1210340098d9701e623b2127c487206d082649888210b6d014e0298002831f2afc03684ec831b0c04648416b8a1243f20aec28f21e1048609b857702b6107c8d740b196ca245c43787ed072a093c1aa8421106a2134269852504ca2a3415080b0819f01a466140918f2a1a1415740798f6e0f12034c98300a7263403c806902422ccc02987950ffa1ea406782b3089205744c3805b0a8e024202dc35516ca262c4a8816d00b505763ca87fd0f4a2fcc5b68c78824301a408dc10b00a5033e03480530f2a033c719810a819f033c0348ce71442245c544891d172e233c599811b173a095c4b0411b84ae27a2067c06919ce288448e89e700f2257c599884080f301a402982b302161d9c224406980a601a403c80cf131901e634480790be20092067c49513220d54029849500d21e5475d898f0bc60f34159818d0d8622847ba891d123e245c4918937130221ec4718a891042123c08d8099199a0c2c30c89870886110428f851914362c5c14f8812814f0d5448e892b16ca1f0c0338555079d006e00d86da80d3014c24a814513020264034898c81331e542b18bcf0f720ffc6d88f4d1dc901a60298495028a26041aa879500d2151c2ba85791f3a41142c784f71f2a264404c808f8f6e45ba034c14513021e546d88a37132225440b08bdb131d019e39d843d1061016e16f85db123a245c467887b172e2a241fe82bd0f3e1cec6a84053930a012e6d2820900b6369403380a700a6261c26b804b0bf217dc3c58795056e2b6c2ce88a880a7023c0348da509ae1e547ee8b2300a5029e047820904d902561388356811f019c2f78da500d23a44067406780d236943ca8b23041201a43de84d700ce023c4c381210096024c0c78095123a2d8486a40958412233c0ae408f8412369402d806709ae3f74029cd4d0412108c2028551099a082403487bd0da6199c2858ee716be467448e891f122e024c46788af11ee2a2449984e517f6186439d816b185612f42498831143620940298d9480cf033c033820900d2322c211406780d2033c33d84d70f7a08242168ba51a0e094c0c281631b4a322c3ca8c3d044e023c15b82cf05961e440338987099a154405380950b0a2602053c7bd0f76184c62191310b1e029c292883d12422efc4c746138a4e3dfc8068a4f03ae0cea033c67b0f2a019c56d859d19d9033e1048da500b608246a6842309ae04844c3855100d208242168099019e26047dc81da8b0b24dc4a8881f130514d61018f7c84131e546d280690ffa2c8410443398d6a3ddc3bb43338066130c2d18f1a856f168c199426d8a16458a034cda50f2a01a44008cfd041101a66d2879504da1ff447c8da504da1ff44b4833909ae36d468f8121166626344c589870bb613342a880690f8a247420282b684db09b46d244a38fe225e2224c7950ffa23e219ccda50f2a1b34136c05b0411019e09085ef00cd099601b80d1016103ae4b48b65130501a61aa898280cf012c03380ea8007265402287f30672000c1d580690aee13a427580e3934e11f434f4003932a000c3ca80e300d30ce441c4003932a0ce4022800300d209940858fdc84cb1e541c383390cf620e419c85770a0101a63ca8b230c0201140858981130a01a44c38cfb06720114266850b126a251c4a48d230a6a0a743a64003867224ec001826d1362))))) (q (q (q (ReplayFast.packedGroup 6 0x37ba084cd6703dd041e25984a70b9d03f662587c312e60d544d740b1816213aa07dcc57021903de37285f10d6a1acc6dd822481e717fc79640eb87223a141d7884d1456083c6ed40e9868a16d43f6820919710356133861514f10346128840f0249033e33981c2818f01bc83740bf8be634ba013c595004e1fa205cc7970c8502d62a38450816740c427b40b182be018a052c2850d7e02863b985c10ee90266779879a8127200c63d864681230a3c05940898202092c6c940838cc21c842f1879f0bbe3104080889080f3080c0fe80b5006611346cc80b880731fec54c88c907ae04d401c4075851e0bd41eb40738aea00843c2838b09d211dc0d9406980de400c1b9855a80bb2b042ab405b85a213aa02bc13702b62eb453091050029014e2ed879f0c69012e1478d3c808b0d0c14e8899112e21ec44382bf063a43bc12480ff006e0344419404386860a74171892b125224c443d8ad3110e208450c82bf0f360c7487783b3042e0ec40db80d5047a03dc01b8ad08083179c40b403f85ea03ca012c1770cfa3dca00dc01f01d100463968774801f0a3c1eb8aa51d96041c52b40099d120722001c00300220024041801b11aa003a00dc011131a00943de8f67010600240848500801f1e5400d8011131a00943de8f670ffa020c3d482dd0482262c00789510cae176c004893713061124190803f0bfa13544c090b51972076c5b08acb11ba1c9c48e892301f6233c4108b77023d00fe00d8011131a00943de8f6700121e543fe82eb001e00444c680251306006c3de8f670012020c22487950ffa1ea41208cb900822602012c011004a020c4c6800f12a200243ca80430d0a264438b803f0746011426a804b130609541c18b61216a09cc761404b807e002449b879516460a52022c03f00222634021868513221c5c0128995001e2544331898f078218848ca905b1d22260a01fc025132a010c34289910022020c004800f0a02151c4a8898d0cc61e5401f8e0b081a03144c78ed907c5010e004800f126e1e543d5804306122ac414a404381060044004800f0086180c1a48b570a02361420787950f560b744c68951126e0be44c18045030a300416c90c700ae0d044c090b5131e3b1444e8991024629bc4c440458012020c49b8f9d0529010e3ca87ab007e13b416780fc804b1ef40014011801224dc00880430cf600940254043804a010c01780090f2a014c03a8985008a262404485a5017e2abc3988e890bde1b8c35281050a6e08ac3b785cf09ce454a029c00f0012014c3ca854880a7010c00d8ab3100219fc4bd4043801224dc00880250086012e022810b1311010e0218009126e399c14a4003801224dc00182948087009400780090f2a006c001804b130a022408582b70cf617bc5ae80330612089c39886e30a6e1c7c3b783350019009600780090f2a19fc6138bf70a91003e007801b808a2622007c00f1b6a006c08d80028037003c001804b130a024c3418795156236d400485ef0026009404482b7074e04cc7ce9003165e068c234400f8f2a003c4c48003029a1ef48a79139067a01a44b4400f8012006c4ca800f0086006c00789950afa44bc4c582af1321003e1818795001e1eaa022c0091981010e06789688037010c0414011930a012c00185071311003e34586890f2a0c0c54a914e80131e5400d80090f4600444b4800f13062a543ff80450d1232248a74045802225a40078983008a016c029841480b70024022867b131600444b4800f130625443ca814b1312006c3ff8991131e0f342984053803600444b4800f13061ffc4c8879500121e8c0418a95132a011475187b70f2a052c88d80c7084a01740d29074808b1e54041801112d2003c4c1814b00361ffc00487a3152a453c0a28981008a17c403c4045803600243d18795002225a400789830ffe2a548a7814b131226444ca864f131e01cc15689868023020c05080830bd6262c037801b00121e8c327868b191226444c685db1da213b42a3856107f62d7c4ca400f8756006c00487a30106003c344868b1912262c4c8805313120abc0218994801f0eac00d80090f46020c007868516ba26444c6805313120b9438b823911e22a2462689871fa642e2007c95105660024327801b01061e544c5800f132a3ca450b86bf123626443fe867f131200444c6400981061e5400487aa801f254400d804513160b241598f6107562644139816d001e1fcc0418015014a1a3a00dc0991312020c3ca8cfd164225a45c089510f520b744c187a50036265402281411322261c139805b0cf6262c0b68823131e0dbc007405b808a26443478b4b079a08e462788f0803702640418795164225a45c0895119fa260c3d287bd0122263402d8685132205844c785f1003601e44c0405b9316020c3ca87a50c9e2c844b48cfd13062e044a88f290d7e024434787df131a02644c480119c4226043db8dfd00b6261c00882cb145216ba02dc64f0a9a016a048c795164225a45c0895119fa260c04887a481331e5459089691702254467e89830f4a000c02980918cfe264433d8a171315020e4c2807580960592007c98312d2260485a8c0907c100261838951060a260c17f89690f2a1e940078995001201d4405819d0a8e020c182898305fe25a41aa87c5156a0c1c4a88e2113021ee40488583131e263433183e280eb) (ReplayFast.packedGroup 6 0xeac418803d11e62ad429e87c11ad20d74242407d841e19ac106874906b605bc48e81e5119e21ec1fd84050c0e26143bf8f9d1b8a0b0a01ec7eb0e3a2b3c41a8849106221c450d86d30cd60ba402c8757097a28ac1ae87c3123a24844678d6900fa10c430281e50efa1dfc6ca82bb015200f20aac20f17d20b74027800305960a3c69e8f5480c70f3c22c404f841e262c4b48be90596000c1a0804f00c626441478681131a176c29d8989011604dc401838d012626540aa854701a61f147908fe5122e1ca460489811512221441b87ed063e03fc2908d6882ab200c09b896902aa163c7f54155871a1fb429b8929073a14ca049c80315320dec1b38ad91c8213148488ac7224a024a031c20f1eaa000c0318a991c82000c3fd820f17d204dc82384e91ca5018e0278745036e083c1a0898b0cd6265429e891d123e233c47b8063131e44b438a843110fd018e3a28003041e19ac1a0853d17d214244c282fd0556245c544891f11ee2654165815500c612dc264887f209611d424087111df5018e17e813707a61f242eb8e5107a20efc0d08ea50e720cf42e98063118505561078be905561e5c165800314f63e74144822902aa16f427b8637066d0556001820f17d204dc2588b25074d013e0aa804f229e083c0018a990a8639047aa4543841e2fa400185090a1e26144c4852d89d204dc3fd9046809f083c5f480030596013c2968a99098a3d52027c2cb00060a3c107896917d20b744ca853b1312022c09b8803009e0e346ef836f93020dbc00089291fae1fb20aac155091714ec4c441559316083c165800305ba150c14181a103be058c6288fc102aa152424583a70a8a26422a4c02d00621e5c527454580060b2c1a0820f0cd61fec1df89951a2e1b4c38881e5086230ba2a1c20f17d214fe728879705fa3e921b7c3410a8e0dbc53d9183132914f661989948a77143c10745379ca21742299c001130114c63fd8c1d0bad14b63fc828f1d161bf456c8a990319149605e845a8a47394421484c90066252c27c4129801a1cc409481f30455147e2fa8ede8a330f1422984548a2f0be45e145119d3e2602152c393072a364a151c2a30549142e2fc842507f1141e1ff84150045024640180908a070f14061842d08a91406653845289cb29842628f1a87e70fcc70a44df884213ea134c5772012191a02fca0f081a3a245078ed10906122481380e502fa017a0e3c5ef0cf2071c30f4165851e059413444d58d0e134e2fa8c108213091c08444cb8be6103430f44418bde19f463f4439888210e225cc40f218e186c0c284de887310e40114437805a042c04d43e3886e0f8c01944b59196152a259c3cd0fba1f6c21c8a98894f17ec88d449b936e16cc4da44958ce214b2249cce71df1123e27b80c51b620fcc0478f9c89172fa439982ca874f0b746558be884f72824107405980b209ea06cc29f01b1003e340800e85ab109416a4305860a0e9a1c5c01d071501e60798078828f1b0c0a3425d8f12097219ec7970679023e00e808e8913145c2c444878a2e1eea23bc5170b5511ae28b858a800f145c00340c98a2e0322230c51708c1117628b845c88b7150c4c344598a76261a22ac53f130d114e7728986889b445c4c3444b88aa261a224c56b130d110e2b78986888315cc4c340bd817a261a061c0c3130d10ee2b68986887315c44c344378b52261a216c5a1130d108e2cf8986884316744c344158ad2261a204c567130d0ffe2b2898687e3158c4c343e788b2261a1f1c5a7130d0f8622d8986879f114c4c343cd8f62261a1e2c7b9130d0ee63da8986875f17e43cb800b084a1aaa069c47f01a503ee3db80fa801f0bd400740e39b0a038a16ac5fd05a90e9e5c28e3683d3200c0f443a5803e10e21d1c01f0a650a4e14984ca87431fdc3ae438b846e11aa1c3caa703dd0e1669f820e80f31edc03c43798f2e331a171c68719450a4617b83a081170b8c045409b81360a421b7c7fb06f10d5e17a900e869300843f3405785ee015a19ec5f920310cd63c78c82864311dc1f8431d85ea401a187c39d148d0c363db8dfc84bf17dc225407b8bee01ea10fc7b704bd03ce3db80f280a3087c02841298bea04a2184c79709690c1e56c870c824f17bc093430594ea07ba181ce5b04710bfe7e781ee85f30fb482c42ef99de0952175ccf305c62072172c53d130d0b7e2a2898685a32c140ce8be4859f1964316405f99be017a05cc5f70171000e001914a8597000c1dc42c98006381215bc0031b3d025e0018096855f000c54242ad8006350214ac003216d09f60018ba08363000c0d8425580062592124c00313c5090600189b8847b000c4064239800627ea113c00306190896001830e841f000c4c94209800627fa0fdc003101107be0018a0283b7000c4e441c9800625f20e1c0030d2506de001868c8367000c4f641a580061a520d1c0030d2106760018a068317233427483fb1f9905960f08301002505860ba918082bf000c7094151801a14442ab414d8006280c4d489ef0876259a0a5cef918962672063c0c71da1050600182ef132504ce67380fc824b301c61c890911be1a8c4b089e9171225e203bca3700ed01e635a80790d65017e02f9130818f283c24180c71e823a6c75b8fac8247000c40380e2823f0ddc12885c4823724a40604113a0ea044c82b410b82a2)) (q (ReplayFast.packedGroup 6 0x25a416291511315042601884e90f5e004c11389f50fc639fc00583ed22fe16e43c48797036e3d0c4b480c1028a163c4c084f9082e3e82071c0310aee042436a84e9081e038c08c80ed1fc21f3410890b51cea2bfc3278178823315dc08484e900621b546848013044e046485a81cd0fc6317c0548aad1f1e3e842e784fd1ca2168c53e81790c9e12543538a1e839b42d40188577021236c436a8013044e2afc8ad81cf02f305e40e641cf8cbe12540128eb0839b3da466782fd0f2e163c23441198aee13a42078db10f66161c51b8ae71eca096c29141098aee0adc8578909119a13a41fd898b131e420466240d180620f342bb86d50842342422a405d82122962018c03113a615fc7688cc3006204643ce89d30de61ebc2bf80d106fe0db402e86d48233046466141298f2e073a08cc03113a60ef4018836d216a274c2bf80d10682083c13d82b7039a301c27483fb08fa04a47b4858f125624c42e788cf104204641d9837a839b00c44e9857f0daa1e5c16383ad09d21e443e680e283572cac305409b88b6239422a40318062307c0e686f50f5e16fc128857f0b0210ec2bb823d035601bc1be80150136283c76a8dd1082614a41188f2b01021e240ee409b8f5e0a9c63a81fd0692026c57380c908ba0efa118c5fd0f5e3f6466c8de708ae45920e6c03104a215fc2c08c1f087615dc107827b035601bc1be8375141e104c0e689890f3642d43d341cd8f660a9c86383b5069106ae0188577198504e6285842508c212ac27b403180621ebc3f186e713ea01c42df86d5047904a614a8bd51c323602054c47d0525024622580a880633b4409c86d50c4e13a41fd812900621e142dc83ed082611f45568fa30b1e0ab2018c20f1da204a427486d500e2189c009827b0fc60f2473f836300160fb411a82310b721e243cb827d036e07840d582d1006200b42c780911fcd04a627486d500e2189c1338db104562afc3b5840f1d1206143f18c5f04fa0b4c14981cd155a04a432a40d193a60db4380840f01a208fc27741399da2330a083c2b717690176163832f09d201746e885ff197a1acc3cb83f5172a04e408343bf9fb23f2a1dec7f707490ed621b80c8874f0174011427b82823a6c13d437d86fa156a13dc27b141609021cbc13702b50cde2bb820f0d7e191c19b8e4a86f726c424d8604805f00bc25743638e120d8a1b7c62b13cd0d8e0118c1f09d603b43f1435b8c4a361416c43378afe14b218fcdeb08b10c3e1f38458803f002c66d8a5b003e1172174c797087d0b2e1ff850714c20a3437590f307bd0b0e7448f090019043e3c6845b08b2043c5f642bb817a0ae466d845285730ee41f085fd0d650aae2fd8bde83d31a0414787331f0a07a452b863b0b4a35aa049c1f101261cca103c7f9077a42441d487e50fea2b1a03dc07d079e081c22d8459021e01ea0efcd050319067e7a480f082ef05dc0cf81de846f3944188879707690836144836303fa4392014c0290b3501de68285f7077203cc35983e707c20f3c6ef80331fca01da03ec5f70e6e01f20f8c7fb21e21f941448c1c83cb0ee4359821f079e008a0c6ce511f4905c6302860b0bc208740b841818f2e01fc3f084fa81170a3c56c87f9011501ee0198fed00f505be1e48a9882ab04dc38287fb011e1c242408530827f1f8403f411b888613aa048c4810991023e144823721e1022e1bd818c80fb0f9c359403d8bde2c9a01cc20f0a1e083c03e8995059600f401c89910d0e000c147896917d20b744c4808b026e200c69e8091071a3f941b7407d859600e44c88003051e083c4b48be905ba14ec4c4808b026e024c69e4039841e3d5401c807d0fd61c4438b808f1319027e01180bd08a9023e01e820f17d20b2c29f8797143d01f603e8995041e2fa40018137007a25a416582dd125200042848981130a013c0788f49061e377c29f8e51131a051c4c7848f011e12b47c4407d841e2fa400181370e8a00f43fd8509130a15dc27481eb0bae103c80b4039841e2fa4165800305ba0e3403e848b026e1fec01c83dd0af60a0c29b407d841e3d544ca838d0e8a01f404f40ff87ce02a62118458813f083c5f48003026e00f44b482cb05ba14244c280f100423d247f2823713021104000811a80fb083c5f48003026e26541c68745007a18044b482e9059606b416e858f020214244c280f1041a00840c08f4906823f9411b82291812260422080bf072e26340a3898f20be01f42a383f109ce2ee42cb809f123a245c015882b19be21ec442885b10da211409f817303e2101c161407d8b9e132425081070d6d013e1b18365045500f61078be90596000c16e804f02aa122c09b803d071a0f641ea87fb050614fc8a7403d841e2fa4001848b026e013c165803d0ff643c41448283183a14da01ec20f17d2000c245813702aa2644027898b0cd625a416e8995229e1b4c01e87ed188e24ac49682b90696233c47b860b13020bf42188ddf1c5a1d5a01ec20f02aa26444c589950da6453c24585ad009e19ac4b48be90006163c01e8929156a14247cc8bfd0f2e41d417e898f09f610946ef8c3f19bd00f62c7820f02aa26444c589950da6453c0278be912d2000c363898f007a03fc5f7879717ce260483a84fb19be109c6ef8c3e807b083c0aa89910fd61c7456789691316122c4ca86d300fa16b416581ad0006) (q (ReplayFast.packedGroup 6 0x41c0498031003604840da410784d200c40498cfb1ca606cc164827503b60724266808b04aa024c288816d097e12d2049c3c70062024c3cc82688127024c1e38031020e047c3fc8268820f041c13a8268820f071c11c82490b22041c018809306ee057c1e341c7878e00c404983770036057e55d878d14e6330a08cc1c716922f0a049c20f011600c400d87f902321bdc0498df68233006c045803118ce2aec3d989891ef2046479e899e823300c400d8abb0f6630243cc803901163cf44d1895321da1774336867481273154018408b806209a4147808b0dee1a1c745809300621fe437b8c8d0292350c23f878b1831024e01887f90d0e0852045c2690232024c0af828500620a3c045830100622aec1498323079a1ecc3c287f9212211dc10384f707be2c0c3e984e8852700c455d87850ff20f5c1ee8a990fa613a4275847d011a1ddc18d84fc850b024c661415f8126319c0af8093823200c4134809310722aec2bb86d50f0a13a42dc802f1605024e01881370116024a08cc03104d20a3c3fc87970d0204641428abb0f163a54593803319862d0408a8de0850b04641e3427580621fe41e684b30dfe2b6421c8b38823309a434080310ff209d42bb81191ff61314323427584d220e4018808b060207a2104cddf07b5041e0d98107041109a600d820e84bb02f451a425189c6319a00dc01b1ea907c61f180c283b317dc3cb81b98f22069412e41b7875a32020d7c54708a9030e1878455018600ca0cec99f16ce26620b7c3e105aa0fe20aac45908aa3b4c8a141139da61162060c7970bee12a43c88085884a044a00dc01b00c200c43fd832702aa030409b80850a124272042c0850061055600d8031116603040aa80311c821f3c0f8415580620c0409b88b30f1a0a4c030878b0ff6175c2e883a3094a2afc26486a5208e18940ec8f131661030600d883900c300c43fd857709d20e8c207828480bb0bc4177401b806233ec02e819d00621fec582801b00c200e44c8879b121e241c47b8a8918c604dc4c78be5035e163c72085d080c3018400d80310ff60a54631408585ee0212030c01b00ba301c0ce803100c200e43cd8909119a03040aa834106ce128c60482511309030600d8c6280c3006c02e80310ff60ddc17a815500c230740bf838b05a61e3413a406180620ddc5828c07033a14e4681878d0f0a39cc35f8c2505a63af40dc816322ce45a427d841b0b1e030449588cf172e181c1b7401b80ba2c140ce80310ff615dc652801b130226440a289690aee00c43fd8d031da21afc674886b1ada2f9200dc16f0f0a15dc36a805d00621fec00d816f0f1a15dc01886411a0501760188cfb00c22cd43cb8269057600e4724805d15860ab202ec0390f36241c544890f11ee00c43fd83130f660d9c0db89850a1a133402e8137131e06be38a8b8d0d8e163c1c685d507b612dc0d7405d928e250c02e8934857700c43fd8839052b0bdc09b808484d3018401887fb0aee329427483fb04d200e44c88295226605145c342698aee3b441344061806233ec0308e52855b267c4b589a3052a26643328a1109b201720dbc0310ff610240db84210452173423a83f282ab00c40aa81f080c3018401c80310ff615dc36a82b70f36393c2c781eb04f905be2bb80310ff61e0c0b787da80c300c43fd837709fe018441c429380620ddc79c406180c207c202ec6c100b9006e274801b015217342eb85a3026e2c0c0d44285957e191a13ec79705fa11a2134c5770062340c1e485390f0a13a420984250b7101b6018826900da130208fc11f006101060f68041113d09ee39687971b35099e744906305ad096e6ff90c284a321e426d889e847f197c4d0423d85da0d1a11ac9c50bba2702118c45f05c908a621084f6840b0edc78f83b280bb24244878907119a237c21588f71512192c02e40b38f2e02ca0eec711057107462168032839f113422a41cd9ca6083a0dbc42108121162018c20f0a1200c44c2405d971a1b1c38a8491020201720c7c991131e3a9c4c24179919a331208ccad90aee0e8436a84e90f0a039c73f85d707da1d6c65840ad815a0e3a084c2851825038e32f879a81330bac68c850f135e267404c80e18cd6276a018c20f00623d52068c79720ea13ec21284a719bd01ce15d80c31fb101b630b818e8063083c03980d1006215dc27589691d3e00c460487f7007201340368ad916ea0d04605811d057e193c43b877315122c62039c20f01a215dc01884eb09d201b407187af13ea28940398c1b070208a40848db10be21aec070845d099210842e7911308a904266e88ed50d75038e068857701c642d401884e907f613ac026803902120744207864f17aa33447b4858f05fa1e5c264919109f504266048039056e25a414a879b023a241c1a1908915121b1c4da40e38aee034427483fb006200e4071898f132229144c540b188420c7a039c57713ea3f84058820500e60c32071c7b309d2074420786171fc5034606887f70aee00c436a83a507421e1407186f70fca03b427987530352381c2618a7c81c70e843c2857709d21fdc19283ed0b710346107857701a2038c3d786d509d2042442a85f10dda36c420780ed004608a435d80e108b90426274804d002600c41138039056e42bc484890710f22a24084834101da3c8c7a384131f82306c25481b71e86) (ReplayFast.packedGroup 6 0xde36c8553174d009e3cd8909156a347445882990b5a135c369890b0aa62ff4412895111461e6c48488cd120e2a244878ac9111605b45c4824d07fa1df43bf8bc5006e20c200fc01b0f6e07342fb847b003e450406083c901a2408c0478022803f1edc17e87970bee34140ef86b51ca209f40fe86f0802f007c02a801713d6439c340851512861e5c09f84de802f005c7ad801b140225a401389b706aa073400f83f1056e1e6c4848ab500021f0c86a89a50d7e01161dc8503003301f48d9401780360154013801f002e00640fd8681198601fc0c0842707c61cd4084401980321a040e6848d008a1cb485a80730b1e10b42118c47014a00ca039c3b907e20c7a022cce70f8624745698d5680870fc42e7810308aa0b943c58785077228bc60184e8802f006c1dd8969003e009c02a81ad002e00660e684210171005e00d89bb135241c414e834300862f2470c8acf008a16c448083b3048619444388277002e006410b888901d5015600d8027003e25a40e6807313de27ac4d880d9003627bc02a81fb01e5015600d89ef19ce1afc4ae83f100ee0dd402a899e80e7006c0138969039a01cc59a8a0112c626dc3cd816d1212233455a887908cd01ce00d8027039a007c4b4807303f603840d780f38d7e339c2fb83b90e5a1ad43598dbb099e0ce2070c01f004e006c03983ba81730fc41e2831e811b02347f540738b5a25a40e684d700e602e41ba80db8f362e9c48488cd156a28843a487c312aa34e423940b9839a0fc42d684d70d7e339c36f86dd00ee123460483750a5e018445c4073803607341f8896905fe259c50a8073070e06ac3bf83fb1b8a0b9a039c01b137625a40a681cd07e21afc0398077878a1cb403e82b91a0a03cc0e8851880e7006c50a82ff0f36242446683fd137621e40e68b8513fa182436583fb09e2013416082a106a1009e00f802700e627ac03b90e680e7009c00f89690266264406d8681051e02e428781cd09ae03843cd8ba71212151c55a8bfd149a01cc4ef4133803e009c06d80fd80360eea06dc99100ef07341f8868110061e5c21082fd03360c4426f81810b9a149c2628230804f009c4c54073878a01ca013c01b0756007c4b4862901b604cc59a8a0122fa258c4f0879b02da24244878907119a2ad45648a8921ba1d2407e8c6f049a27e4412882d11d621d401381bf1062164c3f4871100ee1afc21a8d268267036c71081cd003e25a40838133035f0dd426b879b174e24244668ab50e9205963e180fd06ba143c45c407380e607c43748c79073a080c12e41338d7e339c039898081fb156469c895a81b7073400f83f101b6200c3cb842120ea13ec2e681eb0ba2109426281350826084427840db8036073400f83f10b5a25a426b8b35140245f44b1879b02da24244668ab510f22ff43a48d3913f2026435f87c101b622e204cc3c500ee3414809842d0185007e4c58d570036041c00f896912122ad40b289910d0206bc0fd80fd02661afc2fb872d0ee202646dd8efa835f16b455a81cd09ae066c6738a21136a19ac5fe419b8d020c443cb872d0d36097c155900d1ca23dfc27d4165820e25a400f81651eb60a3c340816512122ad405c8c4b131102e635f8ce700221cb45e88d0f017105963358909156a1d24458890713222a24147880303361f043e18553068228ac3cb82fd02ca163c2cb859909f6286c51d823b00650596147868117ca1fb4388838d1f0a0aac0de917f034205920cdc6810d7e339c3968f84803f007c4c540d99442247456983750f35007e4b481cd01b2041c1ba862909ae1e6c5d389090a8e153455a800114421f0c5fe8341023e256c4a9895512c6258439688030f2e0bf400f815f20ea13ec2e6842522ce131473e415f9006170c728411f974e15543cd89090aa62ad43a4882d10ea217c510811e81b325a40e684d702be041c1ba86dd0dbe18a43cd8909120e2b4c55a88791116000454488b11456209442580d906aa086c39d83931436165c5f2849912a205b45c982bd04ca1e0429540d98dbe1b743cd8909156a22c4416887510be241c544890f159221e406c895482bf25a431481cd09ae0eac1ba810712a2048636f879b12122ad445886dd105a21d442f811f920e2a244878ac910f20362083c01b132903660b6824d04f206ec0cd8ce301b1036e06d80dd058900c609a8030819f242c3698a1112122ad43e180dd120e2a243328299062e154c067835f104a186439d8830819f28444878ac911ee24244668665043a09bc30587570866033a049c0dd0c0e3cc410e88b8806f0b9c22380370b3214aa045c01b229d01ce396807680db1edc06688b106ba31e4210852f00e606ba030c35d0a5e036c08e405d817a31e4039403b87c2142a018c3650411006e045803b0062024c00d87fb00ba047c15d403b806201741bb8093003622cc3c6878b0dee340c60e828d030a00ec1ad405d8062024c00d81cd00ba08bc030405d8126006c0e6806d0aee00c4459878b011607fa00dc20f0126017400d810716a21e340188377011615dc5ba841f15b21bf4038833104260b62083c09300ba006c01883531071017610780310126041c00d812100ba14544a1405d8116041c01880930036048402e87fb0aee32940af84eb009a13a460483fb1c8600c431e866d02da0b0443e88d11a4e18242ee833682bf)))) (q (q (ReplayFast.packedGroup 6 0x43da09aceef0bbe23a2046c48b011a041c24685ad130242d44c680011252225c5788983120235a2046c03521ee00d4073805f0916023440183ab084200d409a80830f36193c41c8981026e00042e88929082a141c146895103621c1c0a640839212243c483800111b62a244d089530106268a09ac48b00be064c3838415026a1da20c9c28f00be1a1c24588031d961d0c1318733107102364b48035011a039e2848098811b017c1dc808d0c9e1e6c060c5331211023637285f10c5e383a01ac48b00be00d4073808d018209040e483f113020a741c8892f0d31039e245805f034e02361e283f109d610840d7819308b2039c0788ed3161a023427c41af878a0fc421081548357001426a832c834f00d424583f100be13ac210804d0326039c26a8969020e1234604811d057e193c43c8b0d121203c46a48e4281cf1c1c073876883270fc46d8842109d60cb48b38c4302a900d601a848a80b31b9402c418b80ca231c6ae416d8886008a07bc3b901ed059e343870705c6134c832416585622ef4888415f8ec6173a0aecdfb067503fe1dc80fe829b2a8c3b9405f803e083a00dc01b00bd04fe00d84868267006c2444125803611aa091c01b22ed048600d8122823f006c8a0411380360a42084c01b10c5040e00d86a081f3006c5b040f380360e22075c01b1491038e00d8b3681c3006c51840db803645ca06cc01b0ec9035e00d9070819b006c52140c3803607ea060c01b03dd02e600d89ba8163006c4bf40a58036253204cc01b139501f600d89f680e7006c4d440678f6e0fc403980c307c20f3c101806680e70fc41dc845880db2424071403587e2200c01a84210ba217340f5813509862c0c2148f2309e1007e4c58f55002e007c0454067946e23ea00fc107003e0734033806d0ca61e6c4838a8912121d140d685ad09ae01cc1f8802b12da00045fe8997136a0f14281805d08aa116c2c7842307c21fb40198a370a6900ae329879b120e2a2448788db0e8e242469a85db119a2ad40488911104200ac07c83951e16209c102402b8ca6176c3cf874700a600ac1ac887501ae14ba039c6530f36241c544890f11b6176c3a389091a6a233455a8091004e260a036c0171319019e0368073003e200c0838017039a019c32985db0f3624244668ab50122241c544890f11b61e7c1478803011e0264458863501ea16647ec87ed071a029403e90a1089e13141018fe5160d02963998fd48133023c4b580770369024636f87c3043a181a047c6530f36241c544890f11b62424047834f0c91023e55a834d0ca6176c3cf8d350c6a342c6fc406d80da2424083801712ee007c0e68001134201dc7ed407d98f215e409a836502be1da203bc80302ba0e5c7f24073820e339c0e680730ca62e9c3cd854703162422039c107002e073426b897713e201b4039890880db005c03640738b5a2dec5fe406d96f61e6a033c3f107721084089803587e2108411481eb0f0a055200fc017020e007c4b4808b002e30e44848ab50e923f444888821120e2a2448788db0002073401a898d00ce254c4aa806d06aa24040294067956a21e4466816d08ce260a01acc3912122ad43a48fd1119a241c544890f11b616b426b8803006a176c3cf8d3500ce068c02c86bf18f22e9c53287c3019a22e40b382b50cb9019e55a874901ea04bc2d286350ba222c41f8405990063f643b8877309863c5201ac3ab0e8a3f4461c89090002135c4af89a10f6e00d4090811e806b0fc405840278f36241c5448067104a0d64324401f820e005c2d681cd09ae007c6738c071fa230e45c4890917fa258200fcce7002e3f444bb8979129e3dbc3cd8a8717ca04944848907032a064c4668ab511be2a247e688b70f8629443f58315114d006614e8aa0802f3d544c5801b003e01cc1dc85f70b5a00640d68027002e1d144b481cd09ae183c33286d312162844484890f120e233455a88f7151234743e1809306ba11cc82a846308de21fc3ab860b0e221c7438d805902c6243443883e107ce20c45e280f5006a3bdc7cc40738b5a009c00f80170e8a25a40e684d700e635fc157801b0e8a42c43cd8ba710d624242368ab51a3a11cc86a40738cca28444848bfd131d006600c90e7003225a400b802716861e6c4848ab51a3a233400f81cd09ae1b4c0b2890a8033006c01381cd003e005c3a2896909ae16b41f880730bee0ee400c83e10122116422d842d202600cc35986bd2282080c7a2401980360ee42fb85ad16861e6c4848ab51a3a1d140a2807d133e140c51b901300321afc5108ba70f8626c4239846300ed01f600d83b90bee16b45a1879b12122ad468e88cd0e8a0514369890b01b61f0c239846308da34e443589530e22026451b8077921a1c3c1f38ddf1ebd01ce00d8b430f36242455a8d1d119a1d140e684d721624354228835d08e64154237886b199635fa013c01b0776006c00b801f13de284448488cd11be241c5448027039a01561f883b90161009e00d89ef0e8a27f418281a705b62e343638247092e1114080851c80330f1400c401f802e007c01390e7121615344c4402781fa007e4c58027035a005c3a282b7020e00dc4b4879b12122ad468e88b10002241c544890f11ee16b40e684d70c1e1b4c5fe8a2b10e601643a887111306263c00f8980804f041c00b8745056e25a40e680271315) (q (ReplayFast.packedGroup 6 0x7f42834029931a3d540268029062600f41d580411426242455a88b11a3a196401b8a13120e2a2448788db159223dc4a88a2b111e0162020c01f035a284c4848ab5116234744838a89121e236c47b88790cb200dc18986010756051c38b8ad505321fa42c78599131e224402084bb1e1a04dc35f84b70a12173c1068f9d1309010632c89371122065c12580410bca0b3a02fc1370602067a014c98d1eaa013401e83130b5a0eac0a38ad5071a00a402f898480532b5432c871717ca284c4848ab50051017e2108067131d00a60148d1d111a3ba451540298202223c45e802907350136026896880b3196438b8ad517ca16641cd8f0d032a36fc2178630809b00f44c680c11425011e28180ff00650106416882910b605cc7758816807b00044c84035933e17a44ce40198a1e0362000c0390001001655a8e2718d6014a000c05f000200d42458019000a00f441c85a5005a19e43cb85ef025a020411b84f91d9e094c00a814f013a366c79380ef02be174201ec05f0cf200f43cb85ef14ae00cc74784f506123a54194805f0cf217bc02086f908223512020c05f004b19e428b8774800b19e401e87970bde0c641888005005a16940c684fb0026089c08881051efe00940c580410216054c0bd87911f3a400c011813f01da0572020c6790bde358c0d98768800b19e4188803d0f2e17bc52b8033149e13d474a818b00823d9409f8005008e1c1c37d82f2808f1e5c2f7867903ae0ca474a864504c2358c3ba81870466171c0ae40058cf21e5c01e80411eca17bc019832914ae00140508b40808319e43cb803d09ea295c18885ef1776011c80184eb09f616ec116401980be00042458019008220e402686f90b4a00b433c87970bde0c4478d823708221d6c59f86450556244a026c5a5025e00b440186790f2e08dc2e88ecf0231010600c88030cf200f43cb85ef00663a3c27a863f1d2a0be46a24019900619e401e87970bde0c6400c8a570066293c32282871d2a0984002822501e5006640187970cf217bc09785a50ba213ec7ce81b3022243d2000c20f003243dc00c8f170032000401a80e70cbe1e6c4848ab51c761cbc4c2401992d2263402f8001006a18043a280190cbe041c3cd8909120e2b4c55a8879151222c44c1835516ca288477e85470aa6029c27588e912a201340b482c48033122c02f801920cd00c632f8c6480331a1c0d581650aea15e420681668003000401a848b00320e7c01888390b4a04bc40180811e36174408b84c501ca0492018c5a5025e200c0ad85d1100a305a00cc0010916017c01880e70032013c0208f9d051a01b40c940318002122c02f80311072200c09b8333050e0cac105834115de091432788aa8063122c401805f009e006402085791f3a0164383828d0c9e1e6c4838a8900da020c2e490a10e221fac1c6803080db200c09b8d3d06560f6c0198e5107850106027880307d213ac0198ddf050e316c018c22507ad006602788030d0e01dc147805907d236c42758ddf006228dc2148d0915da06a2000c20f0002010407a803500e601b4058807d0172035c14e865f0f3624244838879110e07b45448a19003203ac578843d028602bc50e406d80e6000401a805f0c021d1403680e312ed01b6039806d131901ce000807312d6265c11f879b15a642d410d400192d20104245805f130200040d780e68003041c00089090f36193c1a5829d025e200c2d285d10a8e2bac5468163009a04d2020c20f0082041a02ccf9d051a15e438380590ef61dcc6468743034e172439e826300260f7487a81e1044901060208968834f3e740b28b0d09961dec6468cdf0b762c0c27c40418082151c01a848b00be069c24685410a5e245c327823f15d6058c0d881af036715e452f41b1853a221454485d90be220dc10c8521216a422a0d3c54700be260414e834b15d62a342978163009a193c09a865f1e2d04d640185791f3a297c2768707051a1e1c3bd8c8d0b76440a041c22507bd010601a805f0c021d140418041016225dc4b580e392da197c1c8879b0c1a242448389111e16154c056cab51512208409a8ef88083020c01a81a700fa02e403980d7053a197c3cd8909120e221c54480e3015a10f45788e190a4202bc0208834834f020c0d38981035f3c5c036c00100d9069e246803509d6013460490b5057e2a3443b8a89110a334428d908b1301020e4b48083020d064e28a80a48107122c401803500be020c4c080011072242449481370f361744327858f00b205ac3f440839006017c27584e91b620fa40268b03081e00cc22e828701063f5414e800106963afc494811d0d7e193c3b9871104c61fa4738858f042213e2041c8030756001409b80f103560cb42eb8b0d03e61d7c32786b701061e6a046c1a1222900d6245803500be17bc33c808d08421e5c41c831109be0c641f8852708aa0b941dc826a811b1e5c046414d8f2e20e4046c1f90fc2137a01ac20f011a00d487b408d806a3c5c01a80e7091602340a680350a1216b44d590fd210e0d5432f879b17ca243c483891111b62a24410874f1dfa24046c9408d8916017c046814d0dca01742f883c50842115416f8547082a141c1f081e503fa28dc38880fb067e0d041c68f21020d05360468035091620e42108803026e3c6c2e884c50986141c7f28ddf044502361078035011a) (ReplayFast.packedGroup 6 0x3423e87c91fd9002600087970bee04a435a800904b20cf2008c5f70d020a3c0cd8b2700222f442634039800a01f415b879b12122ad401c9029011e047c2a380010f2e0ee42fb81290f2200241f0810e811f01f415b879b0072241c544808f000900ee7ae803a811f00043cb83b90bee04a400481dd070500ee00187c10f86037415b89a51332267c446840502e100e6000807d077200142fb8797007200ec00083b90276076201cc001000a1e5c03e83b90bee00e40dc40899322242c4c54039800200143cb807d077217dc0449039077200e41908418811300043cb83b90bee001c03b879101070214024403ba07e00ec81c407d800a00043cb872d077217dc65e8009067a0c241f0868104b2295203dc0f9070901d603a899880ef0ee42fb8021089201ea03ac317138d01ce18b8f5c80db00042f7900080cf052c62589ae80c73b4400040618f362adc86a4055934a18344db404f800238e40c182f5017e0b0a026d029006a15344f089af102a276a018d03d000100be5d38ef9020500a6673879b174e24242a68ab5135e124c4ce401f80020bdc0844005820e0014017801f134227cc18b804e803f00c4002c98d00aa42d40178005003e260c4c083450052019c48b8db9130900a600089830e8a180434b8b11005208f44a8401f8002015485a802f000a01844c0804d003e1e6c3278067122e3be456586bf0a8e132c28f8556809b00043008b1100b60132030c0551305007e1c88909120e244400f8ab51512208477c8acb087a005c5788eef08e228b2014c3911212244400f8ab510423be40148aca805f2634017803180aa42d44c180050c022b544d28c93009900be018802f1e2d00c603085ad0062197c03140679512177c4c7403180c2015485a80050be21b9403380311255019e1dc84210b5a0e0c6688acf0e221ca415c86b50d66364c1e783e701ea00cc7f681f70a0e073c011406380aa0014300879b121e241c46d8a890432018c2f18b690bbe1e7c04440639cde018c4d1402f800201841f88ed1005e0012030c06700aa197c030406780aa018485a80c3000a18043cd89071512177c3f5871101ee433c031c04d136901864d089b30d5e03a44ee405f87c23a2202dc65f0cee257a02cc31713210156729800500a2419a017c42107e236c427581550f0a13dc017842880a3000417b813c809b2b543cd860d1212241c488801f156a2a244108ef90bbe00a6777847111d1007e1c88f0a800b007c0838005216a00a44f389b100aa267a014c107000a42d400f8981005201444d94029820e00144c090b5003e194c4c2804d130500164c5801f1e2e001400f8403130226442d686530f36242469a808f0052339c41c80010842200c09b82f70596174202ac9c116f62b543cd860d1212241c4888f0b0aba02b2028c9c316f601361a2879b0c1a242448389111e16157455a8a8910420d3470c8bc9120219341d840458d7e339c7ec8776807b142406d40298ca61e6c48488cd0bb62ad40488907174e1f0c7e6834f08e6100441284dd0545009e06c850501b5007e083801f1fa21e6c0028027121223347e88028803f007c0834037800205fc0ba8f9d074d00ae000828f00ae0bd44608075161e13142ba83c900b604bc1f490a10e7a3efa00fc0050056007c01b402b800206b409189a1133e1d140158653132e1e6c02b828f12122ad401e84e90a8e3e745d3845106e61afc87f403d8002194c3cd8909119a0a3c17a85db07f63f3430486bf19ce058c7df8dd103222e6c7cf8a86806f00145bd879b12122334014c3f109d20fec02a912c800b00140834027803e2602002c0051301007e4c5808f131900165bd898b0f36242455a834d120e2a2448788db131200144c64007800201bc768844308920c72001c2b30003083c4b48107007a19c4028803d003e01341aa80070006009c000879b0a5e00dc4848547156a26145108daf0d7e0f040228988803f014400f80290ce200f2014c001006e264200fc0070006007c013804d06aa00041e280291eca125414d8a370a5e047420685471b89014601e8671000e42d402680030f362b4c10d4037809a0d5400380030f3614bc48489071222155455a8a89104234744808619006d009e107804d007a041c4b4848b0b5a26341aa800700061c5c32c8fc3012a2b540138be50a5e242448783930aba157c55a887911ee236c4148a2b0bda288442c849f0c56214c02887d0804f0d5400380030cb23f0c04a852f1212243c4838911156a236c5448821004e1b64510404f99261e6a026c0071305009e1aa89010c321c5c32c8027009a22e41398256809b009c45c80610efe0a7c167879f033100e61dc816e805b1edc210850700c6027a014c7970cfa01641e280e11eca144c51b4007841e001c0834017873237e2003c03920ce00f40148017091600b402686710f360c5c4b5800721ed0136027802c800f0bf40038ddf0099013e729848b0052005c3cb800105fa03c40c6804f000e3382027c27f060219f40d08bb0805b25a4000848b0052005c3cb8229084a137c66f8427031a00b40a2805f130100b6180867d050605da003c1370f2e0bf4078804f002a377c0c6801d03ea00b419d800701922cf41f2405f878a108406840598f2e03141f08512806f0a6401b8a2c809b013c02f4029820e00e401489688083))) (q (ReplayFast.packedGroup 6 0x33a400182dd000e00547aa80870001001e2848985001a001c002800305ba000400480331f3a15d41b9808322f1003600680e7107200140018007001a003c16e8013000a3c5c72481470605004e0008183049e04dc00980210dde189423e848308160cd42e782671ca208040b040138002060c5308f391a2a032c3c68e8914fe008c1ab82d5234a16341d4400f801a001401e400d800e001400182dd0012022c009800103060a5c038822b00420a241b980bb03c6012402781591b623acc07985cb1e9100260348000800f330c003800305ba319c000879700de3b44507800d0256120c3c78e890166298418e842503a604c46924007998600041288019000b00ac000800305ba00146748015020e3d54401813700510016000800500060b74340800f051e001c0048803002609b404681e70ef21dec728872d14ae033418384d0800f001400182dd002e001c633402f8f2e02043f08cdf14ae32c2003c00f006a001a002c005005742d40018f55141605040838e53000202ac271806f1da2283c3c48e8920060fb427b828b0ab6163c2d285bd0b7601148c5401f818e0002002c01f000a03f400fc0011eaa200c00182dd003e33a409b80150053028c0408333050e0f7c1ee834114c20e340698244803f3d5400182dd1ca6000400b828f10061cc401b802b1f7e42447598ae5001604bc0ad8048802f000409b87330096005c08a83a914c213143198244802f0004272804a801b00040f18ed10906283a004c00118ce000c16e8cc30226001c768806f141e04ac2418a61009204cc1f68fc709ee20ec8488476800b000428485150132015c0524003820e00040028003001a002401d8909156a00a403a85510f82005c35f8127092a007c02a4029800a000c00680090076241c5448909156a005c0148c670f82151c017850904b500a60028003001a002463380390051002600180050cf2002401f813f000217bc1bc82e8807f000c00680050cf217bc0a68c668023030c650400d802e01340218005000600fc24a879b12122ad45d3854700220034033403f807e0002026c0010086000c00286bf024e12543cd89111042005c85a807a808700040088003000a19e40368319004601c404b9003003500460008003000a010c008891d15a61e6c24a803f89c6025a008c0110086005c0018005016e151c0008ed1012d00460008003002200fc53f401180020ee4002800300ee00442068e891ec9010e0008005000619e40368319004600fe038811a807700042f7879b0c9e125441c807f0306094a00bc0171ca500e61dc80010f2e0de4114402f80020ee42108f6500be1162014ce490d860c0a00fc3171301005e00180510002000c04b8004802300045a983cb02da13ba007c0010cf217bc093803f03060b8468a8706801319e403680651b1a09ea001c0090006003c15b879b121223340c7898a801f003c0018009056e00e2007c0010006339c00482b7174e151c76884d7005e0182004c003001e0024008890906e21e6a008cce7119a2ad43e18c1500220d144d889ab0bba2d9a008c99f0bba0672004c0010006005c09f800f19ce001409480090022193c1ba889b1df2245c544815106220132008c001000a04a40018ce7174e151c00840098006339c00289a3133e0024014879b003e24241fd8178802f000426b800319ce00ec1ba801680770004007800319ce0014340803b0012226c77c89171512013418883f11da210842748043098a104a026c681198633540c0403b8002135c0018ce7002f2e9c2a38ed10006339c3cd8909156a005c3e1400f801e394a00fc0010f2e04a427481510aea04e2007c00f06ea007c001803999ce2e9c0008547000604fc002812900233b442758151010a06da007c001051e001434082f5003e00d4009800f16760b34008403580021e5c340813b05ea283c76881e900de120c0c0812b1daa0a0423b402f8006339c00bc017174d007e000801f123a2b4c3cd864f06ea0a3c0038013001e330c16683f109d5007e00084d70006339c22887c30a8e0d04768800f06ea005e0018ce7131e262c3cd8909119a17746608092801f0004002813b001e200c66140098cd6267a001c003001200e415b879b12122ad402690290a8e154403a800d80023b44275812109d1002601c8003001a0dd43cd8909156a00244c0802f122220844838a890e8a1a5c0028629002e2b2c71d4017802e154408187bf21860e4470c83b1093a090c477400d801200140cd8c6680130014001874500721a5c31490b500120dd43cd890712222a24410898307062b3c39d88ef048603e41d8400980021e5c39685f70d02066c59383eb05560c240618c131d1200340e581c505ad000e00f80090072264400182b70f3601644cf80cf12a5007e00482b70f36242455a88cd035a007c01d82b70f36016401c401f80120adc3cd80050072007c4c880330a8e01cc5d3403380021cc401b82fd05ea1e5c76884e9002602a43e480330342408200fc2b70f36242455a803900b200d2004ce53000200140048c790dd604ec0388cad0023400c6614009800a00441ba8bdd000a00443968009011e007c3e28341198600043cb872d100601f47ce828d038243242dd8bd302a1023e00280390a8e15344c4807d8002004439685f705fa13ac2748dd10d6e0964722833d1cc6) (q (ReplayFast.packedGroup 5 0x160018005001200540038a0b166a1e6c4848ab500221e5c27580190169002e0088003002e018c22484430026002c01140178012001c00a81a5002213ac27683af0892104a00acc67003600140048003002e004400084eb09da282c32d81c30886151c00e8ba70d7e005200dc00d0012009a006c0050012000c0068011003e13ac50585470111000600d8000803b0354000401984e2000200bc4e3000100563b580008027431c000401180de0002006c2a70001002e0c280008013000400182a70012002c00a800d0c9e016c00980010012000c153800b001a016c2f7864f00da001400887070df201ac863861d02ca319a009c013174a000433c85ef054e002c5938797075e08dc017815720c61cd419480df0e0e0092009c0010bde19e4800806f200500360018009001a003e729800100de283c078840f1889003600680090002006c633400d8002000c1538009001600141e2800f0bde19e480080131ac62f0c008817d0032141c880800d01361494280401380020f14372870706d602f403582a910cd003e0008003054e0024005800514161e6c4838a89001e006400987eb0e2205ac2f8821f0059004e2d68a0b0f36241c544890f11b6000c1c6898d0026263c185898320fe0a92009c001078a0a9c02e88810059003e00280090186319c0008003054e002c002806f141e3b4425c84430e0d002e00082fb0306093c0184009820e000400e800500120dd4505879b120e2a2448788db12122ad40058003002611942978ba708a20d0435f82210f6e003c2fb872d00f22ebc573879703bd003e73280051c763c5c39d800e802700041ba800514161e6c4848ab500060f1400980170a5d004e1ba800514161e6c4848ab5119a16b40018547001a339c3e180131cca0c0c2708cc4803b0004002800906ea282c3cd8909156a002c001806f00c6000415385471f3a11441b48c011c5207f43db90c9021a03ec0a883f70839006600083f11da1005e228834100ba005c006c001078a0a9c02e800c802f01041b0400b98ce002c004800100de000c2758a0f090604cc8638413003a0622005cc670002002400280c300de000400183c5054e13ac276844308923b5420990c700461e4400581d51c521e5c0d18148801f0d640294009801e0022009c9c1046a024a007c00100060a9c0558e52801b116c02383cf08f1002663380078002001400182a7003d0016000800316fe394a001c003000e282c00180070282394c000806f09c600240018007000a264416e8f551da2283c0849003003e15d41fd82b70ab602cc1f7898b0b1e3c144c740098002001404584e31ca5001e72980070006) (ReplayFast.packedGroup 0 0x41e419c08380030002003c0068e528003319c00280010015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438600 : (runProg 6 (evenMask 217) (s2438600,get4 s2438600 0) p2438600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h27 h44 h58 h59 h61 h63 h64 h91 h100 h105 h107 h122 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u36 := (R (R (R Z4065 u27 27) u91 91) u100 100)
  have good : Claims4 f s2438600 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3309,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1043,Z4163,Z1043,Z1043⟩,Z1701,Z2541⟩,⟨⟨(R u107 Z507 107),Z3570,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1193,(R u70 Z1947 70),Z2680⟩,⟨⟨(R u7 Z706 7),Z3839,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1418,(R u107 (R Z2222 u105 105) 107),Z2796⟩,⟨⟨Z884,(R (R Z4063 u27 27) u91 91),Z884,Z884⟩,Z1528,Z2374,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3339,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1077 6),(R u107 Z1783 107),(R Z2589 u122 122)⟩,⟨⟨(R Z577 u108 108),Z3654,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u57 Z1226 57),(R u71 Z1988 71),(R Z2721 u61 61)⟩,⟨⟨Z755,Z3878,Z755,Z755⟩,(R Z1452 u61 61),Z2289,Z2819⟩,⟨⟨Z931,Z4084,Z931,Z931⟩,(R (R Z1582 u91 91) u127 127),Z2412,Z3087⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3413,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1118 7),Z1866,Z2639⟩,⟨⟨Z619,Z3757,Z619,Z619⟩,(R Z1293 u58 58),(R u36 Z2028 36),Z2754⟩,⟨⟨(R u1 Z795 1),Z4024,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,Z2326,(R Z2857 u127 127)⟩,⟨⟨Z976,Z4116,Z976,Z976⟩,Z1618,Z2469,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z450,Z3510,Z450,Z450⟩,(R u71 Z1155 71),(R Z1902 u69 69),Z2656⟩,⟨⟨(R u70 Z664 70),Z3805,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1387,(R u44 Z2128 44),Z2776⟩,⟨⟨Z840,Z4043,Z840,Z840⟩,Z1508,Z2351,Z2892⟩,⟨⟨Z1000,Z4143,Z1000,Z1000⟩,Z1640,(R u57 Z2497 57),Z3208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3313 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1053 u69 69),Z1724,(R Z2565 u58 58)⟩,⟨⟨(R u44 Z542 44),Z3593,(R u44 Z542 44),(R u44 Z542 44)⟩,Z1200,Z1952,Z2688⟩,⟨⟨(R u71 Z721 71),Z3859,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1422 u91 91),(R u44 (R u36 Z2237 36) 44),Z2802⟩,⟨⟨(R Z894 u66 66),(R (R Z4069 u27 27) u91 91),(R Z894 u66 66),(R Z894 u66 66)⟩,Z1532,Z2379,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3375,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1091 70),(R (R Z1795 u67 67) u100 100),Z2594⟩,⟨⟨Z587,Z3670,Z587,Z587⟩,(R u121 Z1251 121),(R u71 Z1997 71),Z2729⟩,⟨⟨Z768,Z3882,Z768,Z768⟩,Z1460,(R Z2301 u61 61),(R u63 Z2824 63)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4088,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R (R Z1586 u91 91) u127 127),(R u107 Z2421 107),(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3425,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1126 7),Z1879,Z2644⟩,⟨⟨(R Z628 u69 69),Z3765,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1303,(R (R Z2060 u72 72) u100 100),Z2758⟩,⟨⟨(R u1 Z809 1),Z4028,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1487,Z2330,Z2863⟩,⟨⟨Z981,Z4120,Z981,Z981⟩,Z1623,Z2476,Z3186⟩⟩,⟨⟨⟨Z457,Z3521,Z457,Z457⟩,Z1164,(R u6 Z1914 6),Z2660⟩,⟨⟨(R u70 Z673 70),Z3817,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1391,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2782⟩,⟨⟨Z856,(R (R Z4048 u27 27) u91 91),Z856,Z856⟩,Z1512,Z2359,Z2899⟩,⟨⟨Z1004,Z4148,Z1004,Z1004⟩,(R u1 Z1656 1),(R u57 Z2505 57),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3318,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u6 Z1063 6),(R (R Z1741 u66 66) u100 100),Z2573⟩,⟨⟨Z556,Z3610,Z556,Z556⟩,(R Z1210 u72 72),(R u7 Z1967 7),(R Z2697 u100 100)⟩,⟨⟨(R u71 Z729 71),Z3864,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1426 u91 91),(R u44 (R u36 Z2241 36) 44),Z2806⟩,⟨⟨Z898,(R (R Z4073 u27 27) u91 91),Z898,Z898⟩,(R u63 Z1538 63),(R u63 Z2385 63),(R (R u121 (R Z2945 u105 105) 121) u122 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3382,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1099 70),(R u44 (R u36 Z1810 36) 44),(R Z2619 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3733,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1263 u91 91),(R u71 Z2003 71),Z2745⟩,⟨⟨Z777,Z3886,Z777,Z777⟩,Z1468,Z2306,Z2836⟩,⟨⟨Z953,Z4095,Z953,Z953⟩,(R Z1609 u64 64),Z2437,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z427,Z3446,Z427,Z427⟩,(R u71 Z1139 71),Z1884,Z2648⟩,⟨⟨(R u6 Z638 6),Z3780,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1312,(R u57 Z2074 57),Z2762⟩,⟨⟨(R u65 Z824 65),(R (R Z4033 u27 27) u91 91),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,Z2335,(R Z2881 u64 64)⟩,⟨⟨Z988,Z4134,Z988,Z988⟩,Z1628,(R Z2484 u108 108),Z3193⟩⟩,⟨⟨⟨Z466,Z3545,Z466,Z466⟩,Z1178,(R u6 Z1925 6),(R u36 Z2664 36)⟩,⟨⟨(R u70 Z679 70),Z3826,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1395,(R (R Z2169 u108 108) u122 122),Z2786⟩,⟨⟨(R Z866 u2 2),Z4054,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1517,Z2363,Z2906⟩,⟨⟨(R Z1027 u5 5),Z4153,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1676 65),(R u121 Z2519 121),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3327,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1071 6),(R (R Z1745 u66 66) u100 100),Z2580⟩,⟨⟨Z565,Z3616,Z565,Z565⟩,(R Z1215 u72 72),(R u7 Z1974 7),Z2703⟩,⟨⟨Z739,Z3874,Z739,Z739⟩,Z1440,Z2278,Z2813⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4079,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u63 Z1550 63),(R u63 Z2398 63),Z3052⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3388,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1105,Z1852,Z2627⟩,⟨⟨Z612,Z3746,Z612,Z612⟩,Z1280,(R u36 Z2017 36),Z2750⟩,⟨⟨(R Z786 u72 72),Z4018,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1477,Z2317,Z2845⟩,⟨⟨Z966,Z4099,Z966,Z966⟩,(R Z1613 u64 64),(R Z2459 u64 64),(R u121 Z3150 121)⟩⟩,⟨⟨⟨Z437,Z3491,Z437,Z437⟩,(R u71 Z1148 71),Z1892,Z2652⟩,⟨⟨(R u6 Z650 6),Z3787,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1320 u122 122),(R u44 Z2119 44),Z2767⟩,⟨⟨(R u65 Z832 65),Z4039,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1497,Z2343,Z2887⟩,⟨⟨Z993,Z4138,Z993,Z993⟩,Z1636,Z2488,Z3204⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3564,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1187 u8 8),(R u70 Z1940 70),Z2674⟩,⟨⟨(R u7 Z694 7),Z3830,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1414,(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2791⟩,⟨⟨Z876,Z4058,Z876,Z876⟩,Z1522,Z2368,Z2910⟩,⟨⟨Z1035,Z4158,Z1035,Z1035⟩,(R Z1687 u105 105),(R u121 Z2528 121),Z3305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3310,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1045,Z4165,Z1045,Z1045⟩,(R u36 Z1705 36),Z2548⟩,⟨⟨(R u107 Z513 107),Z3585,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1194,(R u70 Z1949 70),Z2682⟩,⟨⟨(R u71 Z714 71),Z3841,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1419,(R u44 (R u36 Z2234 36) 44),Z2797⟩,⟨⟨Z886,(R (R Z4064 u27 27) u91 91),Z886,Z886⟩,Z1529,Z2376,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3341,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1079,Z1784,(R Z2591 u122 122)⟩,⟨⟨(R Z578 u108 108),Z3661,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u57 Z1234 57),(R u71 Z1991 71),(R Z2722 u61 61)⟩,⟨⟨Z758,Z3879,Z758,Z758⟩,(R Z1453 u61 61),(R Z2297 u61 61),(R u63 Z2820 63)⟩,⟨⟨Z937,Z4085,Z937,Z937⟩,(R (R Z1583 u91 91) u127 127),(R u107 Z2413 107),Z3096⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3415,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1120 7),Z1869,Z2641⟩,⟨⟨Z622,Z3758,Z622,Z622⟩,(R Z1294 u58 58),Z2045,Z2755⟩,⟨⟨(R u1 Z798 1),Z4025,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1482,(R Z2327 u105 105),(R Z2858 u127 127)⟩,⟨⟨Z977,Z4117,Z977,Z977⟩,Z1619,Z2470,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z451,Z3512,Z451,Z451⟩,(R u71 Z1156 71),Z1905,(R u36 Z2657 36)⟩,⟨⟨(R u70 Z667 70),Z3806,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1388,(R u44 Z2130 44),Z2778⟩,⟨⟨Z845,Z4044,Z845,Z845⟩,Z1509,Z2356,Z2893⟩,⟨⟨Z1001,Z4144,Z1001,Z1001⟩,(R u1 Z1647 1),(R u57 Z2499 57),(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3314 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1055 u69 69),Z1725,(R Z2567 u58 58)⟩,⟨⟨(R u44 Z543 44),Z3596,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1202,Z1958,Z2691⟩,⟨⟨(R u71 Z723 71),Z3860,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1423 u91 91),(R u44 (R u36 Z2238 36) 44),Z2803⟩,⟨⟨(R Z895 u66 66),(R (R Z4070 u27 27) u91 91),(R Z895 u66 66),(R Z895 u66 66)⟩,Z1533,Z2380,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3376,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1093 70),(R u36 Z1800 36),(R Z2615 u59 59)⟩,⟨⟨Z590,Z3675,Z590,Z590⟩,(R u121 Z1252 121),(R u71 Z1999 71),Z2733⟩,⟨⟨Z771,Z3883,Z771,Z771⟩,Z1462,(R Z2302 u61 61),Z2829⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4091,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1587,(R Z2432 u127 127),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3441,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1127 7),Z1880,Z2645⟩,⟨⟨(R Z632 u69 69),Z3775,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1306,(R (R Z2063 u72 72) u100 100),Z2759⟩,⟨⟨(R u1 Z811 1),Z4029,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,Z2331,Z2871⟩,⟨⟨Z982,Z4121,Z982,Z982⟩,Z1624,Z2477,Z3187⟩⟩,⟨⟨⟨Z459,Z3522,Z459,Z459⟩,Z1168,(R u6 Z1915 6),(R u36 Z2661 36)⟩,⟨⟨(R u70 Z674 70),Z3818,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1392,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2783⟩,⟨⟨Z858,Z4049,Z858,Z858⟩,Z1513,Z2360,Z2902⟩,⟨⟨Z1013,Z4149,Z1013,Z1013⟩,(R u1 Z1659 1),(R u57 Z2506 57),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3319,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1065 6),(R (R Z1742 u66 66) u100 100),Z2574⟩,⟨⟨Z558,Z3613,Z558,Z558⟩,(R Z1212 u72 72),(R u7 Z1968 7),(R Z2698 u100 100)⟩,⟨⟨(R u71 Z730 71),Z3866,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,(R u44 Z2242 44),Z2807⟩,⟨⟨Z902,(R (R Z4074 u27 27) u91 91),Z902,Z902⟩,(R u63 Z1543 63),(R u63 Z2390 63),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3384,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1100 70),(R u36 Z1812 36),Z2623⟩,⟨⟨(R Z602 u5 5),Z3735,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1269,(R u71 Z2004 71),Z2747⟩,⟨⟨Z778,Z4015,Z778,Z778⟩,Z1471,Z2310,Z2838⟩,⟨⟨Z956,Z4096,Z956,Z956⟩,(R Z1610 u64 64),(R u44 Z2440 44),(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z428,Z3470,Z428,Z428⟩,(R u71 Z1142 71),Z1886,Z2649⟩,⟨⟨(R u6 Z642 6),Z3783,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1317 u122 122),(R u57 Z2081 57),Z2764⟩,⟨⟨(R u65 Z826 65),Z4034,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1493,Z2337,(R Z2883 u64 64)⟩,⟨⟨Z989,Z4135,Z989,Z989⟩,Z1629,Z2485,Z3194⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3546,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1181,Z1926,Z2665⟩,⟨⟨Z682,Z3827,Z682,Z682⟩,(R Z1400 u27 27),(R u107 Z2214 107),Z2787⟩,⟨⟨(R Z868 u2 2),Z4055,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1518,Z2365,Z2907⟩,⟨⟨Z1031,Z4154,Z1031,Z1031⟩,(R u65 Z1679 65),(R u121 Z2522 121),Z3302⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3328,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1073 6),Z1746,Z2583⟩,⟨⟨Z574,Z3617,Z574,Z574⟩,Z1216,(R u7 Z1976 7),Z2706⟩,⟨⟨Z745,Z3875,Z745,Z745⟩,Z1442,Z2280,(R u63 Z2814 63)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4081,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R Z1555 u27 27),(R Z2404 u43 43),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3390,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1110,Z1857,Z2629⟩,⟨⟨Z613,Z3749,Z613,Z613⟩,Z1283,Z2019,Z2751⟩,⟨⟨(R Z787 u72 72),Z4019,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1478,(R Z2323 u105 105),(R Z2853 u127 127)⟩,⟨⟨Z973,Z4100,Z973,Z973⟩,Z1614,Z2463,(R Z3155 u127 127)⟩⟩,⟨⟨⟨Z440,Z3495,Z440,Z440⟩,(R u71 Z1150 71),Z1895,(R u36 Z2653 36)⟩,⟨⟨(R u6 Z651 6),Z3789,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1321 u122 122),(R u44 Z2121 44),Z2768⟩,⟨⟨(R u65 Z834 65),Z4040,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1499,Z2345,Z2888⟩,⟨⟨Z995,Z4140,Z995,Z995⟩,Z1637,(R u57 Z2490 57),(R Z3205 u122 122)⟩⟩,⟨⟨⟨Z474,Z3566,Z474,Z474⟩,(R Z1189 u8 8),(R u70 Z1941 70),Z2675⟩,⟨⟨(R u7 Z695 7),Z3833,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,(R (R u107 (R Z2219 u105 105) 107) u108 108),Z2792⟩,⟨⟨Z878,Z4059,Z878,Z878⟩,Z1523,Z2369,Z2911⟩,⟨⟨Z1037,Z4159,Z1037,Z1037⟩,Z1693,(R u121 Z2529 121),Z3306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z3311 u127 127),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1048,(R u36 Z1707 36),(R Z2562 u58 58)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3589,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1196,(R u70 Z1950 70),Z2684⟩,⟨⟨(R u71 Z717 71),Z3854,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1420,(R u44 Z2235 44),Z2800⟩,⟨⟨Z889,(R (R Z4066 u27 27) u91 91),Z889,Z889⟩,Z1530,Z2377,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3372,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1086 70),(R u107 Z1786 107),(R Z2592 u122 122)⟩,⟨⟨(R Z579 u108 108),Z3663,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u57 Z1235 57),(R u71 Z1993 71),(R Z2725 u61 61)⟩,⟨⟨(R Z760 u8 8),Z3880,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1455,(R Z2299 u61 61),(R u63 Z2821 63)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4086,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1584 u127 127),(R u107 Z2415 107),(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3417,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),(R Z1874 u5 5),Z2642⟩,⟨⟨Z625,Z3762,Z625,Z625⟩,(R Z1295 u58 58),Z2051,Z2756⟩,⟨⟨(R u1 Z802 1),Z4026,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1485,(R Z2328 u105 105),Z2859⟩,⟨⟨Z978,Z4118,Z978,Z978⟩,Z1620,Z2471,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z453,Z3517,Z453,Z453⟩,Z1158,(R u6 Z1909 6),Z2658⟩,⟨⟨(R u70 Z668 70),Z3810,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1389,(R Z2142 u58 58),Z2780⟩,⟨⟨Z847,Z4045,Z847,Z847⟩,Z1510,Z2357,Z2896⟩,⟨⟨Z1002,Z4145,Z1002,Z1002⟩,(R u1 Z1650 1),(R u57 Z2502 57),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z3315 u127 127),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1057,Z1727,Z2570⟩,⟨⟨Z554,Z3602,Z554,Z554⟩,Z1204,(R u7 Z1962 7),(R Z2694 u100 100)⟩,⟨⟨(R u71 Z726 71),Z3861,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1424 u91 91),(R u44 Z2239 44),Z2804⟩,⟨⟨(R Z896 u66 66),(R (R Z4071 u27 27) u91 91),(R Z896 u66 66),(R Z896 u66 66)⟩,Z1534,Z2381,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3378,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),(R u44 (R u36 Z1804 36) 44),(R Z2616 u59 59)⟩,⟨⟨Z596,Z3684,Z596,Z596⟩,(R u121 Z1260 121),(R u71 Z2000 71),Z2736⟩,⟨⟨Z772,Z3884,Z772,Z772⟩,Z1465,Z2304,Z2833⟩,⟨⟨Z951,Z4093,Z951,Z951⟩,Z1595,Z2435,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨Z421,Z3443,Z421,Z421⟩,(R u7 Z1129 7),Z1881,Z2646⟩,⟨⟨Z633,Z3776,Z633,Z633⟩,Z1307,(R u57 Z2070 57),Z2760⟩,⟨⟨Z814,Z4030,Z814,Z814⟩,Z1490,Z2332,Z2875⟩,⟨⟨Z986,Z4132,Z986,Z986⟩,Z1625,(R Z2482 u108 108),Z3188⟩⟩,⟨⟨⟨Z460,Z3524,Z460,Z460⟩,Z1170,(R u6 Z1920 6),Z2662⟩,⟨⟨(R u70 Z676 70),Z3823,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1393,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2784⟩,⟨⟨Z860,Z4050,Z860,Z860⟩,Z1514,Z2361,Z2903⟩,⟨⟨Z1022,Z4150,Z1022,Z1022⟩,(R u65 Z1670 65),Z2511,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3320,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1067 6),(R (R Z1743 u66 66) u100 100),Z2577⟩,⟨⟨Z559,Z3614,Z559,Z559⟩,(R Z1213 u72 72),(R u7 Z1971 7),(R Z2699 u100 100)⟩,⟨⟨(R u71 Z732 71),Z3868,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1430,(R u44 (R u36 Z2243 36) 44),(R u63 Z2808 63)⟩,⟨⟨Z905,(R (R Z4075 u27 27) u91 91),Z905,Z905⟩,(R u63 Z1544 63),(R u63 Z2392 63),(R u121 (R u107 Z3028 107) 121)⟩⟩,⟨⟨⟨Z368,Z3385,Z368,Z368⟩,(R u70 Z1102 70),(R u44 (R u36 Z1814 36) 44),Z2625⟩,⟨⟨Z609,Z3737,Z609,Z609⟩,Z1274,Z2005,Z2748⟩,⟨⟨Z781,Z4016,Z781,Z781⟩,Z1475,Z2311,Z2839⟩,⟨⟨Z962,Z4097,Z962,Z962⟩,(R Z1611 u64 64),(R u44 Z2442 44),(R u121 Z3148 121)⟩⟩,⟨⟨⟨Z431,Z3472,Z431,Z431⟩,(R u71 Z1144 71),Z1889,(R u36 Z2650 36)⟩,⟨⟨(R u6 Z644 6),Z3784,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1318 u122 122),(R u57 Z2083 57),Z2765⟩,⟨⟨(R u65 Z828 65),Z4035,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1494,Z2339,(R Z2884 u64 64)⟩,⟨⟨Z990,Z4136,Z990,Z990⟩,Z1634,(R Z2486 u108 108),Z3198⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3550,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1184 u8 8),(R u70 Z1935 70),(R u36 Z2666 36)⟩,⟨⟨Z686,Z3828,Z686,Z686⟩,Z1412,(R u107 Z2215 107),Z2788⟩,⟨⟨Z873,Z4056,Z873,Z873⟩,Z1519,Z2366,Z2908⟩,⟨⟨Z1032,Z4155,Z1032,Z1032⟩,(R u65 Z1682 65),(R u121 Z2523 121),Z3303⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3333,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1074 6),(R u36 Z1749 36),Z2586⟩,⟨⟨(R Z575 u108 108),Z3619,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u57 Z1223 57),(R u7 Z1978 7),Z2707⟩,⟨⟨Z749,Z3876,Z749,Z749⟩,(R Z1450 u61 61),Z2283,(R u63 Z2815 63)⟩,⟨⟨Z925,Z4082,Z925,Z925⟩,Z1562,(R u107 Z2409 107),Z3083⟩⟩,⟨⟨⟨Z391,Z3408,Z391,Z391⟩,(R u7 Z1113 7),Z1860,Z2630⟩,⟨⟨Z616,Z3752,Z616,Z616⟩,(R Z1291 u58 58),(R u36 Z2023 36),Z2752⟩,⟨⟨(R Z789 u72 72),Z4021,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1479,(R Z2324 u105 105),(R Z2854 u127 127)⟩,⟨⟨Z974,Z4114,Z974,Z974⟩,Z1616,Z2464,Z3158⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3501,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1152 71),(R Z1900 u69 69),Z2654⟩,⟨⟨(R u6 Z653 6),Z3801,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1375,Z2122,Z2770⟩,⟨⟨(R u65 Z835 65),Z4041,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1500,Z2346,Z2890⟩,⟨⟨Z998,Z4141,Z998,Z998⟩,Z1638,(R u57 Z2493 57),(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R (R (R Z499 u3 3) u27 27) u43 43),Z3568,(R (R (R Z499 u3 3) u27 27) u43 43),(R (R (R Z499 u3 3) u27 27) u43 43)⟩,Z1190,(R u70 Z1944 70),Z2677⟩,⟨⟨(R u7 Z700 7),Z3835,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1416,(R (R u107 (R Z2220 u105 105) 107) u108 108),Z2793⟩,⟨⟨Z880,Z4060,Z880,Z880⟩,Z1525,Z2371,(R u57 Z2926 57)⟩,⟨⟨Z1039,Z4160,Z1039,Z1039⟩,(R u36 Z1696 36),(R u121 Z2531 121),Z3307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z3312 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1051 u69 69),Z1710,(R Z2563 u58 58)⟩,⟨⟨Z527,Z3591,Z527,Z527⟩,Z1198,(R u70 Z1951 70),Z2686⟩,⟨⟨(R u71 Z720 71),Z3858,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,(R u44 Z2236 44),Z2801⟩,⟨⟨(R Z892 u66 66),(R (R Z4068 u27 27) u91 91),(R Z892 u66 66),(R Z892 u66 66)⟩,Z1531,Z2378,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3373,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1089 70),(R u107 Z1789 107),(R Z2593 u122 122)⟩,⟨⟨Z580,Z3668,Z580,Z580⟩,(R u121 Z1249 121),(R u71 Z1994 71),(R Z2726 u61 61)⟩,⟨⟨(R Z761 u8 8),Z3881,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1457,(R Z2300 u61 61),(R u63 Z2823 63)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4087,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R (R Z1585 u91 91) u127 127),(R u107 Z2419 107),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3418,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1124 7),(R Z1875 u5 5),Z2643⟩,⟨⟨(R Z627 u69 69),Z3763,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1301,(R (R Z2059 u72 72) u100 100),Z2757⟩,⟨⟨(R u1 Z804 1),Z4027,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1486,Z2329,Z2860⟩,⟨⟨Z979,Z4119,Z979,Z979⟩,Z1622,Z2475,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z454,Z3519,Z454,Z454⟩,Z1163,(R u6 Z1912 6),(R u36 Z2659 36)⟩,⟨⟨(R u70 Z670 70),Z3816,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1390,Z2161,Z2781⟩,⟨⟨Z854,Z4046,Z854,Z854⟩,Z1511,Z2358,Z2897⟩,⟨⟨Z1003,Z4147,Z1003,Z1003⟩,(R u1 Z1655 1),(R u57 Z2503 57),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3317,Z141,Z141⟩,(R u6 Z1060 6),Z1736,Z2571⟩,⟨⟨Z555,Z3608,Z555,Z555⟩,Z1207,(R u7 Z1965 7),(R Z2696 u100 100)⟩,⟨⟨(R u71 Z727 71),Z3862,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1425 u91 91),(R u44 (R u36 Z2240 36) 44),Z2805⟩,⟨⟨(R Z897 u66 66),(R (R Z4072 u27 27) u91 91),(R Z897 u66 66),(R Z897 u66 66)⟩,Z1537,Z2382,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3380,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1097 70),(R u36 Z1806 36),(R Z2618 u59 59)⟩,⟨⟨Z599,Z3710,Z599,Z599⟩,(R u121 Z1261 121),(R u71 Z2002 71),Z2742⟩,⟨⟨Z775,Z3885,Z775,Z775⟩,Z1466,Z2305,Z2835⟩,⟨⟨Z952,Z4094,Z952,Z952⟩,Z1601,(R u44 Z2436 44),(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z424,Z3445,Z424,Z424⟩,(R u7 Z1130 7),Z1883,Z2647⟩,⟨⟨(R u6 Z635 6),Z3778,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1309,(R u57 Z2072 57),Z2761⟩,⟨⟨(R u65 Z821 65),Z4032,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,Z2334,(R Z2880 u64 64)⟩,⟨⟨Z987,Z4133,Z987,Z987⟩,Z1626,(R Z2483 u108 108),Z3192⟩⟩,⟨⟨⟨Z463,Z3534,Z463,Z463⟩,Z1176,(R u6 Z1923 6),(R u36 Z2663 36)⟩,⟨⟨(R u70 Z677 70),Z3824,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1394,(R (R Z2168 u105 105) u122 122),Z2785⟩,⟨⟨Z863,Z4052,Z863,Z863⟩,Z1516,Z2362,Z2904⟩,⟨⟨(R Z1025 u5 5),Z4151,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1673 65),(R u121 Z2516 121),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3321,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1069 6),(R Z1744 u66 66),Z2579⟩,⟨⟨Z564,Z3615,Z564,Z564⟩,(R Z1214 u72 72),(R u7 Z1973 7),Z2700⟩,⟨⟨Z735,Z3873,Z735,Z735⟩,Z1431,Z2276,(R u63 Z2811 63)⟩,⟨⟨Z911,Z4077,Z911,Z911⟩,(R u63 Z1549 63),(R u63 Z2396 63),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3386,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1103 70),(R u36 Z1822 36),Z2626⟩,⟨⟨Z610,Z3739,Z610,Z610⟩,Z1277,Z2011,Z2749⟩,⟨⟨Z784,(R (R Z4017 u27 27) u91 91),Z784,Z784⟩,Z1476,Z2316,Z2844⟩,⟨⟨Z964,Z4098,Z964,Z964⟩,(R Z1612 u64 64),(R u44 Z2448 44),(R u121 Z3149 121)⟩⟩,⟨⟨⟨Z433,Z3483,Z433,Z433⟩,(R u71 Z1146 71),Z1890,Z2651⟩,⟨⟨(R u6 Z648 6),Z3786,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1319 u122 122),Z2117,Z2766⟩,⟨⟨(R u65 Z830 65),Z4037,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,Z2341,(R Z2885 u64 64)⟩,⟨⟨Z992,Z4137,Z992,Z992⟩,Z1635,(R Z2487 u108 108),Z3200⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3563,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1186 u8 8),(R u70 Z1938 70),(R u36 Z2667 36)⟩,⟨⟨(R u7 Z688 7),Z3829,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1413,(R (R u107 (R Z2217 u105 105) 107) u108 108),Z2790⟩,⟨⟨Z875,Z4057,Z875,Z875⟩,Z1520,Z2367,Z2909⟩,⟨⟨Z1034,Z4156,Z1034,Z1034⟩,(R u65 Z1685 65),(R u121 Z2525 121),Z3304⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3335,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1076 6),(R u36 Z1752 36),(R Z2588 u122 122)⟩,⟨⟨(R Z576 u108 108),Z3620,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u57 Z1225 57),Z1979,Z2713⟩,⟨⟨Z751,Z3877,Z751,Z751⟩,(R Z1451 u61 61),Z2287,(R u63 Z2817 63)⟩,⟨⟨Z928,Z4083,Z928,Z928⟩,Z1563,Z2410,Z3085⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3412,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1116 7),Z1863,Z2636⟩,⟨⟨Z618,Z3756,Z618,Z618⟩,(R Z1292 u58 58),Z2025,Z2753⟩,⟨⟨Z792,Z4023,Z792,Z792⟩,Z1480,(R Z2325 u105 105),(R Z2856 u127 127)⟩,⟨⟨Z975,Z4115,Z975,Z975⟩,Z1617,Z2465,Z3178⟩⟩,⟨⟨⟨Z448,Z3505,Z448,Z448⟩,(R u71 Z1153 71),(R Z1901 u69 69),(R u36 Z2655 36)⟩,⟨⟨(R u70 Z661 70),Z3803,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1386,Z2124,Z2771⟩,⟨⟨(R u65 Z837 65),Z4042,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1502,Z2348,Z2891⟩,⟨⟨Z999,Z4142,Z999,Z999⟩,Z1639,(R u57 Z2496 57),(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u107 Z504 107),Z3569,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1191,(R u70 Z1946 70),Z2678⟩,⟨⟨(R u7 Z701 7),Z3837,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1417,(R (R u107 Z2221 107) u108 108),Z2794⟩,⟨⟨Z882,Z4061,Z882,Z882⟩,Z1526,Z2372,(R u57 Z2927 57)⟩,⟨⟨Z1041,Z4162,Z1041,Z1041⟩,Z1699,(R u121 Z2532 121),Z3308⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438600 ok2438600)
