import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2444370 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 901182) (lf 286727) (lf 286727)) (node (lf 88859811120685952352403462) (lf 10201735192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 864796144299327662) (lf 68725987057755)) (node (node (lf 1204243) (lf 3359011) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 128655075131446) (lf 7315234859) (lf 7315234859)) (lf 113812943986883) (lf 123709890961569)) (node (node (lf 7969714099905612644488) (lf 3162443) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557187603) (lf 7315529805) (lf 1925227)) (node (node (lf 14966579355) (lf 3449251) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051498) (lf 6107619411) (lf 110620845065368920025317422))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 2031633) (lf 26940786663461) (lf 26940786663461)) (lf 106115691323553) (lf 139103322218715)) (node (node (lf 3556941843) (lf 3260715) (lf 3556941843) (lf 3556941843)) (node (lf 8707709976289488486564) (lf 123158187999296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535120453701) (lf 13060772241828601151522)) (node (node (lf 102814874558611) (lf 3490135) (lf 102814874558611) (lf 102814874558611)) (lf 34638441930775) (lf 5436465223) (lf 130857723322570)) (node (node (lf 88521357631641) (lf 12080685108) (lf 88521357631641) (lf 88521357631641)) (lf 33539064504349) (lf 12617996332616565440534) (lf 1657386792662171728))) (node (node (node (lf 6198790635083801870468) (lf 3260685) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222793) (lf 16644243480) (lf 101716705222793) (lf 101716705222793)) (lf 5570617411) (lf 6510338079)) (node (node (lf 47832447049751) (lf 3522871) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226795) (lf 15302574166) (lf 12819226795) (lf 12819226795)) (lf 128107132035209) (lf 13208364209366475784230)) (node (node (lf 6241394717) (lf 3514795) (lf 6241394717) (lf 6241394717)) (lf 31339772813337) (lf 16040714439) (lf 132507057873069)) (node (node (lf 6644080675) (lf 16107044869) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 123709622509721) (lf 9445818464107209818288))) (node (node (node (lf 9961593105864873607174) (lf 3375385) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 117659824472116) (lf 102816082665643) (lf 102816082665643)) (lf 918844288368394372) (lf 1008928926440472734)) (node (node (lf 7896026205551422750854) (lf 3408193) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030849709) (lf 138553498501216) (lf 132503030849709) (lf 132503030849709)) (lf 120410282221763) (lf 132506789404841)) (node (node (lf 2214846491) (lf 3285391) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 132505178595533) (lf 9298226494919463764140)) (node (node (lf 125905424130211) (lf 12886007872) (lf 125905424130211) (lf 125905424130211)) (lf 4362592287) (lf 12765570287955625001034) (lf 16712016089)))) (node (node (node (node (lf 1204359) (lf 141304224686273) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 12214255633) (lf 100617059377319) (lf 100617059377319)) (lf 860289795624386718) (lf 6241869853)) (node (node (lf 1812127763) (lf 3309861) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 105565599039546) (lf 7315234853) (lf 7315234853)) (lf 127007486189767) (lf 123709622460577)) (node (node (lf 7969822190145161560200) (lf 3178833) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1482805) (lf 14027432139) (lf 59930565173323)) (node (node (lf 8191210140627843104918) (lf 3391869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559963) (lf 6107586579) (lf 132507192058063))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 98966247473176) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197728417) (lf 139103322218701)) (node (node (lf 3557007381) (lf 3309873) (lf 3557007381) (lf 3557007381)) (node (lf 7449485359) (lf 131954281152576) (lf 7449485359) (lf 7449485359)) (lf 1477220814650114056) (lf 15638241445)) (node (node (lf 120407194820755) (lf 3440987) (lf 120407194820755) (lf 120407194820755)) (lf 11437233557518980268054) (lf 7449731147) (lf 130857655943338)) (node (node (lf 123708011454623) (lf 12885426181) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977645) (lf 12617996332616565440534) (lf 1657386792527724592))) (node (node (node (lf 368669) (lf 3211535) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 105564391079976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624713411) (lf 6376087583)) (node (node (lf 100615582834835) (lf 3277113) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040583343) (lf 16644751446) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443769480) (lf 131407143297191)) (node (node (lf 10805813403) (lf 3408231) (lf 10805813403) (lf 10805813403)) (lf 35737953542185) (lf 53331750412361) (lf 139104127639757)) (node (node (lf 3422904355) (lf 16912449541) (lf 3422904355) (lf 3422904355)) (lf 139101174472877) (lf 136904298930377) (lf 811059))) (node (node (node (lf 1433759) (lf 3490073) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 128654940913716) (lf 129205167038635) (lf 129205167038635)) (lf 1026932878649892996) (lf 1585320401457348640)) (node (node (lf 84626873552489231146975240) (lf 3178821) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751766697) (lf 2031844) (lf 106114751766697) (lf 106114751766697)) (lf 129206509461699) (lf 136905372803301)) (node (node (lf 2080595991) (lf 3441009) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 123709085556937) (lf 7584211051)) (node (node (lf 8412526037914533249156) (lf 14630469639) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4228341807) (lf 12765570287405265141786) (lf 141303956185273)))) (node (node (node (node (lf 1597587) (lf 141303956119745) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 14362001425) (lf 127005338427555) (lf 127005338427555)) (lf 35738356228129) (lf 8389402717)) (node (node (lf 5570256915) (lf 3375401) (lf 5570256915) (lf 5570256915)) (node (lf 12684992683) (lf 126456320278586) (lf 12684992683) (lf 12684992683)) (lf 127008023044291) (lf 9445746397716005126304)) (node (node (lf 50031738707987) (lf 3424597) (lf 50031738707987) (lf 50031738707987)) (lf 33538930286613) (lf 14027432133) (lf 13355938164705535475786)) (node (node (lf 53330676293663) (lf 3506557) (lf 53330676293663) (lf 53330676293663)) (lf 104466222637210) (lf 186923151409172) (lf 1080995317913796814))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 109961363914776) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595545760) (lf 1135028616763637916)) (node (node (lf 810733705035423876) (lf 3473717) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4228243495) (lf 123158724870216) (lf 4228243495) (lf 4228243495)) (lf 119310502125765) (lf 1062977070777794724)) (node (node (lf 981871590655615122) (lf 3277151) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954168998) (lf 14027448523) (lf 68726792478797)) (node (node (lf 123708011454617) (lf 14362386518) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311901) (lf 122609976533143) (lf 132507192074417))) (node (node (node (lf 1417373) (lf 3326223) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 15302197288) (lf 1400875) (lf 1400875)) (lf 4899512387) (lf 123710025195735)) (node (node (lf 118209782161559) (lf 3440955) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446959) (lf 128657491050586) (lf 62126769446959) (lf 62126769446959)) (lf 58829979623499) (lf 127558852591782)) (node (node (lf 10805813397) (lf 3539303) (lf 10805813397) (lf 10805813397)) (lf 11511056563710617518104) (lf 62127843418185) (lf 132507057823917)) (node (node (lf 11476967587) (lf 11274616839) (lf 11476967587) (lf 11476967587)) (lf 9298010295745849426076) (lf 1008925627905540248) (lf 2040037))) (node (node (node (lf 139273) (lf 3244315) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 102266795671606) (lf 129205167022243) (lf 129205167022243)) (lf 47834058006599) (lf 123710025212121)) (node (node (lf 10330428900450345582600) (lf 3211591) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 7084346957107568115856) (lf 16644882534) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1053955576194228418) (lf 136904835899561)) (node (node (lf 6375596055) (lf 3539313) (lf 6375596055) (lf 6375596055)) (lf 136902151184537) (lf 8265082710607389065360) (lf 7584210991)) (node (node (lf 30239321546787) (lf 1867911) (lf 30239321546787) (lf 30239321546787)) (lf 96111964126363120197550110) (lf 122610245001371) (lf 208915598770268)))) (node (node (node (node (lf 172037) (lf 1157563658807279808) (lf 172037) (lf 172037)) (node (lf 8486285992611741450374) (lf 15033573472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11806208974138999439392) (lf 8389369933)) (node (node (lf 10403111059) (lf 3522857) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 138550948364346) (lf 15906250925) (lf 15906250925)) (lf 8486466154191170060422) (lf 6913024067)) (node (node (lf 10404369013426501148690) (lf 3359063) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11363464594523139899412) (lf 15906480325) (lf 131407546245323)) (node (node (lf 53330676293657) (lf 10201636888) (lf 53330676293657) (lf 53330676293657)) (lf 1548349) (lf 1761367) (lf 1076488969238724782))) (node (node (node (lf 40134926082057) (lf 3227913) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160359) (lf 15302066200) (lf 128105521160359) (lf 128105521160359)) (lf 1597507) (lf 6510338139)) (node (node (lf 30238650343447) (lf 3408183) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 16644636744) (lf 11879702695) (lf 11879702695)) (lf 114912455614601) (lf 1612349146651181126)) (node (node (lf 4093878299) (lf 3408225) (lf 4093878299) (lf 4093878299)) (lf 104465886920854) (lf 13893198023) (lf 13429734148749316948012)) (node (node (lf 8265006124671624741008) (lf 1867781) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557187757) (lf 999917878962077846) (lf 132506789224625))) (node (node (node (lf 647175) (lf 3277077) (lf 647175) (lf 647175)) (node (lf 58827831861283) (lf 100067638165556) (lf 58827831861283) (lf 58827831861283)) (lf 112713432342723) (lf 123710025162911)) (node (node (lf 118209782210711) (lf 3211583) (lf 118209782210711) (lf 118209782210711)) (node (lf 91880723694654925561987088) (lf 126458870415456) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12175328513094859710530) (lf 128108608659657)) (node (node (lf 14832345237) (lf 3457387) (lf 14832345237) (lf 14832345237)) (lf 136901614297269) (lf 101553901283135817486237712) (lf 139104127590573)) (node (node (lf 29139809902627) (lf 12214255623) (lf 29139809902627) (lf 29139809902627)) (lf 4362592315) (lf 52233044189259) (lf 138555109966004))) (node (node (node (lf 1187977) (lf 3178785) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 119858981978166) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687948871) (lf 141302345490641)) (node (node (lf 101715094446217) (lf 3408201) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827363070096) (lf 138554169589866) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 6241755211) (lf 132506789159081)) (node (node (lf 12819112095) (lf 3473779) (lf 12819112095) (lf 12819112095)) (lf 9150418326558640242840) (lf 712787) (lf 7449960527)) (node (node (lf 56628540137507) (lf 16107233392) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372719) (lf 120960977551514) (lf 16980484317))))) (node (node (node (node (node (lf 286739) (lf 770110) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 11274616849) (lf 96218610196643) (lf 96218610196643)) (lf 864796144299327646) (lf 53332555816989)) (node (node (lf 1543675923) (lf 3178789) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 131953610063926) (lf 3288703013) (lf 3288703013)) (lf 118210990497987) (lf 141302345474257)) (node (node (lf 7969822190145161576596) (lf 3195211) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959873587) (lf 6241755205) (lf 61030211084387)) (node (node (lf 12819095703) (lf 3187075) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051482) (lf 5839151171) (lf 132507192090855))) (node (node (node (lf 1351813) (lf 3227907) (lf 1351813) (lf 1351813)) (node (lf 31339370061863) (lf 2031761) (lf 31339370061863) (lf 31339370061863)) (lf 106115557171377) (lf 123709890977949)) (node (node (lf 29139004497941) (lf 3309867) (lf 29139004497941) (lf 29139004497941)) (node (lf 1433647) (lf 15302393920) (lf 1433647) (lf 1433647)) (lf 40136939708425) (lf 15906709733)) (node (node (lf 120407060603027) (lf 3539287) (lf 120407060603027) (lf 120407060603027)) (lf 34638307680279) (lf 6376005711) (lf 130857723322538)) (node (node (lf 123705863954589) (lf 12214255621) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860085) (lf 1540282755446358038) (lf 1657386792662171696))) (node (node (node (lf 7379382255801213173892) (lf 3293453) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289417) (lf 138548666662936) (lf 128104984289417) (lf 128104984289417)) (lf 6644359235) (lf 6376087639)) (node (node (lf 84022336846697872777953286) (lf 3178809) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452267) (lf 126458199326806) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443769540) (lf 131407277777095)) (node (node (lf 4093878293) (lf 3195235) (lf 4093878293) (lf 4093878293)) (lf 35737953558569) (lf 16040845519) (lf 139104127639781)) (node (node (lf 2886000675) (lf 16107217008) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 136903762043081) (lf 9445818464106941382832))) (node (node (node (lf 1302663) (lf 3408153) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 123157382692916) (lf 129204361732267) (lf 129204361732267)) (lf 8412634141899923931268) (lf 1004422578034032798)) (node (node (lf 1253401) (lf 3440961) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 15436906598) (lf 106114751783081) (lf 106114751783081)) (lf 129206375243971) (lf 136904835915977)) (node (node (lf 2214846487) (lf 3309935) (lf 2214846487) (lf 2214846487)) (lf 136901614297257) (lf 123709085573321) (lf 9298240007367613317292)) (node (node (lf 125905692565667) (lf 13422878792) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148527) (lf 12765570287955625000986) (lf 16712016057)))) (node (node (node (node (lf 1335431) (lf 141304224555201) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 12215001142) (lf 127005338443943) (lf 127005338443943)) (lf 1581121) (lf 68725718605901)) (node (node (lf 3422740499) (lf 3162407) (lf 3422740499) (lf 3422740499)) (node (lf 7315365933) (lf 117660227125306) (lf 7315365933) (lf 7315365933)) (lf 127008023060679) (lf 9445746397716005191888)) (node (node (lf 1269787) (lf 3342673) (lf 1269787) (lf 1269787)) (lf 33538930286643) (lf 13758980293) (lf 59930565173291)) (node (node (lf 1318945) (lf 3416479) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 6241804309) (lf 132507192058031))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 10920724719606218145828) (lf 100065759117336) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115288670369) (lf 139103322218653)) (node (node (lf 83417800140907063963435012) (lf 3375413) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 16644571200) (lf 3154468903) (lf 3154468903)) (lf 1477224663142154248) (lf 128108474179749)) (node (node (lf 120409073901723) (lf 3490139) (lf 120409073901723) (lf 120409073901723)) (lf 11437260579116744491030) (lf 6375989319) (lf 1941613)) (node (node (lf 106113677893785) (lf 12885991488) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977629) (lf 122610110881991) (lf 141303419363565))) (node (node (node (lf 630813) (lf 3244303) (lf 630813) (lf 630813)) (node (lf 8560118005452542083208) (lf 109962437656616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624729795) (lf 6376054863)) (node (node (lf 118207768879251) (lf 3309881) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 138552827412566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443753096) (lf 130857454854342)) (node (node (lf 10537361557) (lf 3424615) (lf 10537361557) (lf 10537361557)) (lf 35737953542169) (lf 62127843434569) (lf 139104127639725)) (node (node (lf 6644129827) (lf 139271) (lf 6644129827) (lf 6644129827)) (lf 139101174472861) (lf 123709622395033) (lf 679987))) (node (node (node (lf 1695903) (lf 3522841) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 131953475846196) (lf 102816082649251) (lf 102816082649251)) (lf 1630279) (lf 12986944728738600452128)) (node (node (lf 10330428900450345598996) (lf 3195205) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132503030833321) (lf 16913301628) (lf 132503030833321) (lf 132503030833321)) (lf 129207314800843) (lf 132506789388489)) (node (node (lf 4228112411) (lf 3457393) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 132505178579145) (lf 7584211047)) (node (node (lf 8412526040113556504708) (lf 15033171975) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228341791) (lf 122610379350219) (lf 141303956054201)))) (node (node (node (node (lf 1597603) (lf 141303419248833) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 14362484822) (lf 127005875298467) (lf 127005875298467)) (lf 35738356162593) (lf 6510321693)) (node (node (lf 82814444134824463330082835) (lf 3408169) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906218155) (lf 128655343566906) (lf 15906218155) (lf 15906218155)) (lf 127008023109831) (lf 9445746397715736690848)) (node (node (lf 10404224882845128286226) (lf 3473749) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464596172608782372) (lf 14832771277) (lf 13355938164705535475754)) (node (node (lf 35736342732825) (lf 3539325) (lf 35736342732825) (lf 35736342732825)) (lf 855787295844155546) (lf 186922480205844) (lf 1080995317913796782))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 101716168335525) (lf 117657945423896) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595480224) (lf 1135030266232406172)) (node (node (lf 1237015) (lf 3506485) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 15302459464) (lf 7449468967) (lf 7449468967)) (lf 128106595147973) (lf 1892455)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (lf 104465954168982) (lf 14027448519) (lf 68726792478765)) (node (node (lf 7084274890716363292816) (lf 14630469637) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810925) (lf 122060287959238) (lf 141303419363537))) (node (node (node (lf 1679517) (lf 3490067) (lf 1679517) (lf 1679517)) (node (lf 32438613270563) (lf 128654135607336) (lf 32438613270563) (lf 32438613270563)) (lf 5167947843) (lf 123710025195727)) (node (node (lf 100615985488019) (lf 3506491) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695672361) (lf 16644784218) (lf 62125695672361) (lf 62125695672361)) (lf 58829979639883) (lf 130857387475110)) (node (node (lf 12684894365) (lf 3359083) (lf 12684894365) (lf 12684894365)) (lf 106115288719541) (lf 62128917192781) (lf 139104396091597)) (node (node (lf 11476983971) (lf 11275395112) (lf 11476983971) (lf 11476983971)) (lf 9298023808193998979228) (lf 1117012018962432152) (lf 2039989))) (node (node (node (lf 270353) (lf 3277083) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 105565330604086) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630151028807) (lf 123710025212113)) (node (node (lf 88520954929289) (lf 3227975) (lf 88520954929289) (lf 88520954929289)) (node (lf 8855234388183685070992) (lf 138553901154406) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1053962173398221003) (lf 128108474212521)) (node (node (lf 6375858207) (lf 3359091) (lf 6375858207) (lf 6375858207)) (lf 136901614182553) (lf 8855378520966094717072) (lf 7449960551)) (node (node (lf 56627600613411) (lf 15435874311) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405495) (lf 122060556427466) (lf 208915598770236)))) (node (node (node (node (lf 303109) (lf 3162371) (lf 303109) (lf 303109)) (node (lf 8486322024707362447494) (lf 1867793) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691421873) (lf 8389369885)) (node (node (lf 84672462880915) (lf 3162411) (lf 84672462880915) (lf 84672462880915)) (node (lf 12684992677) (lf 109964048269376) (lf 12684992677) (lf 12684992677)) (lf 8486466157489772093574) (lf 6913024035)) (node (node (lf 87421711769747) (lf 3408215) (lf 87421711769747) (lf 87421711769747)) (lf 11363464596172608667668) (lf 15906611405) (lf 131407546245291)) (node (node (lf 87045020344130017658339344) (lf 11274616837) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738222026805) (lf 52232641470535) (lf 1974385))) (node (node (node (lf 79790579942186610048679940) (lf 3178765) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716705222821) (lf 126454038577176) (lf 101716705222821) (lf 101716705222821)) (lf 4765294659) (lf 6510338135)) (node (node (lf 47830836387863) (lf 3424567) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243183) (lf 138551887888456) (lf 12819243183) (lf 12819243183)) (lf 119310502125705) (lf 1612349146651181094)) (node (node (lf 6241361947) (lf 3440993) (lf 6241361947) (lf 6241361947)) (lf 1515577) (lf 14966972619) (lf 13429788193594314162220)) (node (node (lf 1335331) (lf 1867909) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 122060220711062) (lf 9445818464107210014928))) (node (node (node (lf 385055) (lf 3211543) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 102266661453876) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907571876035) (lf 122610245099727)) (node (node (lf 6715326495144419672198) (lf 3277119) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 91882494649641645491191824) (lf 128657893703776) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 113813212455107) (lf 128108608659625)) (node (node (lf 14832607389) (lf 3195245) (lf 14832607389) (lf 14832607389)) (lf 106115288719529) (lf 101553901350691461298487312) (lf 9298240007368016167116)) (node (node (lf 29140078370853) (lf 12214919222) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211743) (lf 52233044189211) (lf 17249018089))) (node (node (node (lf 1319057) (lf 3211553) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 123157516910646) (lf 1417261) (lf 1417261)) (lf 98530627489893313900199942) (lf 123710025113761)) (node (node (lf 119309428007061) (lf 3424585) (lf 119309428007061) (lf 119309428007061)) (node (lf 3691421747) (lf 16644964464) (lf 3691421747) (lf 3691421747)) (lf 7315497035) (lf 136904835670185)) (node (node (lf 14966595743) (lf 3506547) (lf 14966595743) (lf 14966595743)) (lf 9150449853405299277976) (lf 745555) (lf 7449960495)) (node (node (lf 56628540203047) (lf 2031623) (lf 56628540203047) (lf 56628540203047)) (lf 106115691372703) (lf 122060489179290) (lf 1153060608667254972))))) (node (node (node (node (node (lf 548883) (lf 7382745150) (lf 548883) (lf 548883)) (node (lf 100616656707747) (lf 12080021521) (lf 100616656707747) (lf 100616656707747)) (lf 864796144299262110) (lf 6241869901)) (node (node (lf 1812111379) (lf 3195173) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 16644489270) (lf 7315267629) (lf 7315267629)) (lf 127007083520195) (lf 123709890896033)) (node (node (lf 7969822186296669536392) (lf 3260747) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3691405347) (lf 7315497029) (lf 61030211084363)) (node (node (lf 14966579351) (lf 3219847) (lf 14966579351) (lf 14966579351)) (lf 11584825526706189451290) (lf 5839151123) (lf 132507192090831))) (node (node (node (lf 1613957) (lf 3260675) (lf 1613957) (lf 1613957)) (node (lf 31339370061861) (lf 16912449553) (lf 31339370061861) (lf 31339370061861)) (lf 106115557171361) (lf 139103053766861)) (node (node (lf 1946361877) (lf 3178801) (lf 1946361877) (lf 1946361877)) (node (lf 3288719399) (lf 126456722931776) (lf 3288719399) (lf 3288719399)) (lf 44535120453641) (lf 130307766132933)) (node (node (lf 120409073885339) (lf 3359067) (lf 120409073885339) (lf 120409073885339)) (lf 11437260579666835947558) (lf 7449747535) (lf 1071986469458493610)) (node (node (lf 106113677910169) (lf 12214902838) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 1540278906820018198) (lf 13577312605488510795824))) (node (node (node (lf 7379454313395251101828) (lf 3326221) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 98967321215016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644392003) (lf 52232909938719)) (node (node (lf 84023517438318590189256710) (lf 3211577) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226791) (lf 128657222615126) (lf 12819226791) (lf 12819226791)) (lf 8560226109437932765320) (lf 131407277777063)) (node (node (lf 6241361941) (lf 3309923) (lf 6241361941) (lf 6241361941)) (lf 35737953558553) (lf 8781650092566125297862) (lf 130307900350669)) (node (node (lf 3422871587) (lf 2031621) (lf 3422871587) (lf 3422871587)) (lf 106115557138605) (lf 119311441666201) (lf 9445818463007429755056))) (node (node (node (lf 1433735) (lf 3424537) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 15302295604) (lf 102815948431523) (lf 102815948431523)) (lf 1026930679425286276) (lf 1843297)) (node (node (lf 18143619768341) (lf 3522881) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849705) (lf 15705342058) (lf 132503030849705) (lf 132503030849705)) (lf 129207314784459) (lf 136904835915945)) (node (node (lf 4228128799) (lf 3342703) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 132505178595529) (lf 1957999)) (node (node (lf 125905692598437) (lf 14362001415) (lf 125905692598437) (lf 125905692598437)) (lf 34638576148511) (lf 12765570287955624935450) (lf 16711884985)))) (node (node (node (node (lf 1597575) (lf 141303956250849) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 12885426193) (lf 127005875314855) (lf 127005875314855)) (lf 35738356260897) (lf 68725718605853)) (node (node (lf 5570224147) (lf 3227943) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 123157785346106) (lf 11879686315) (lf 11879686315)) (lf 118211393151171) (lf 8302034753247350751392)) (node (node (lf 50031738724379) (lf 3375445) (lf 50031738724379) (lf 50031738724379)) (lf 33538661834789) (lf 14832738507) (lf 61030076801099)) (node (node (lf 53328528793629) (lf 3441021) (lf 53328528793629) (lf 53328528793629)) (lf 105015911211163) (lf 6241689621) (lf 131407411994831))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 10920724719606218145800) (lf 102264782405656) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 7121298999747529801888) (lf 1135030266232520908)) (node (node (lf 86321931657363) (lf 3391797) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 138551351017536) (lf 4228243499) (lf 4228243499)) (lf 1477224663142137864) (lf 15906676933)) (node (node (lf 120409073868947) (lf 3342685) (lf 120409073868947) (lf 120409073868947)) (lf 101717107859607) (lf 7449731143) (lf 68727060930667)) (node (node (lf 123705863938201) (lf 13422862408) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311925) (lf 122610110881943) (lf 132507192107217))) (node (node (node (lf 630829) (lf 3260687) (lf 630829) (lf 630829)) (node (lf 8560118009301034123400) (lf 119858042454056) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 111063963566275) (lf 6376054815)) (node (node (lf 100615985504407) (lf 3359035) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 123159932829786) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 130857454854310)) (node (node (lf 12684861595) (lf 3457383) (lf 12684861595) (lf 12684861595)) (lf 31339638497305) (lf 62128917192783) (lf 139104396091621)) (node (node (lf 87650737709102135901454371) (lf 10200743943) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9298023808194401697964) (lf 136904298930329) (lf 203416228479026))) (node (node (node (lf 1695919) (lf 3162395) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 16644472884) (lf 129204361715875) (lf 129204361715875)) (lf 47833655337027) (lf 1585320401457250336)) (node (node (lf 10330428896601853558792) (lf 3342661) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132504104607917) (lf 128658296356966) (lf 132504104607917) (lf 132504104607917)) (lf 129207314768067) (lf 132506789388457)) (node (node (lf 6375596059) (lf 3482023) (lf 6375596059) (lf 6375596059)) (lf 106115288604825) (lf 132506252353741) (lf 62129856897103)) (node (node (lf 8412526040113757855876) (lf 15033491552) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228309039) (lf 122610379350171) (lf 1153058409375531192)))) (node (node (node (node (lf 873787397950718084) (lf 1157563659344281824) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875364007) (lf 14630469649) (lf 127005875364007) (lf 127005875364007)) (lf 11806208975238779568176) (lf 68725987057741)) (node (node (lf 10134659219) (lf 3424553) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 131953878499386) (lf 11879686309) (lf 11879686309)) (lf 7896134315035445444742) (lf 9445746396616225063072)) (node (node (lf 10404368998033204142098) (lf 3490133) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464596172608782356) (lf 15906513101) (lf 13355938164705535279146)) (node (node (lf 53328528777241) (lf 3383707) (lf 53328528777241) (lf 53328528777241)) (lf 103366643761306) (lf 1531274456344330260) (lf 1080995317913600174))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 101716705222823) (lf 119856968712216) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933327044768) (lf 1826911)) (node (node (lf 30238247673875) (lf 3522869) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449600047) (lf 126457259802696) (lf 7449600047) (lf 7449600047)) (lf 110514274869385) (lf 61029808365639)) (node (node (lf 2214830107) (lf 3342687) (lf 2214830107) (lf 2214830107)) (lf 101167352037526) (lf 14966989007) (lf 68727060930637)) (node (node (lf 8264866511433774596240) (lf 15033171973) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570810909) (lf 122060287959190) (lf 132507191877809))) (node (node (node (lf 1679533) (lf 3522835) (lf 1679533) (lf 1679533)) (node (lf 58827831877675) (lf 16644374568) (lf 58827831877675) (lf 58827831877675)) (lf 5167980613) (lf 123710025195679)) (node (node (lf 118208171532435) (lf 3522875) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446957) (lf 138553095848026) (lf 62126769446957) (lf 62126769446957)) (lf 58829979607107) (lf 132506789404901)) (node (node (lf 14832378013) (lf 3391851) (lf 14832378013) (lf 14832378013)) (lf 101717107974313) (lf 62128917192777) (lf 139104396091565)) (node (node (lf 93469629776035) (lf 12080021511) (lf 93469629776035) (lf 93469629776035)) (lf 1564735) (lf 1117015867454455960) (lf 2072805))) (node (node (node (lf 401425) (lf 3391773) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 109963377180726) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687899719) (lf 123710025212065)) (node (node (lf 119307817394327) (lf 3342663) (lf 119307817394327) (lf 119307817394327)) (node (lf 8855301943827497320592) (lf 131957099724906) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1679437) (lf 136905372803273)) (node (node (lf 10805829787) (lf 3391859) (lf 10805829787) (lf 10805829787)) (lf 9150449853405433594024) (lf 8855446076609906966672) (lf 61030076833871)) (node (node (lf 56628003282983) (lf 15436144742) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405487) (lf 999920078253801626) (lf 208915598639164)))) (node (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (node (lf 8486322024707295297670) (lf 1867921) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691421857) (lf 105181121531399715726917660)) (node (node (lf 1220629) (lf 3195179) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 117660629778496) (lf 15906218149) (lf 15906218149)) (lf 8486466157489704943750) (lf 7181459523)) (node (node (lf 102815008792731) (lf 3424599) (lf 102815008792731) (lf 102815008792731)) (lf 1499191) (lf 8707854109071898132676) (lf 130307900137643)) (node (node (lf 87046200935750735069642768) (lf 11275378728) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311931) (lf 52232641470487) (lf 62129856946257))) (node (node (node (lf 79791760605864921497911300) (lf 3195149) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168319113) (lf 128653061865496) (lf 101716168319113) (lf 101716168319113)) (lf 5033730115) (lf 53332690001951)) (node (node (lf 47832447000599) (lf 3473719) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040468655) (lf 119861129461846) (lf 16040468655) (lf 16040468655)) (lf 128107132035269) (lf 1612345298024710182)) (node (node (lf 2214830101) (lf 3473761) (lf 2214830101) (lf 2214830101)) (lf 35737953558581) (lf 16040714443) (lf 132507057873125)) (node (node (lf 2617548835) (lf 15435874309) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 123709622509769) (lf 9445818464107210014896))) (node (node (node (lf 647199) (lf 3227927) (lf 647199) (lf 647199)) (node (lf 10994736874783114616866) (lf 105565196386356) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125907840311491) (lf 122610245099679)) (node (node (lf 7895918115861830975622) (lf 3350935) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91882494649641645356941328) (lf 131956428636256) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 120410416455883) (lf 136905372803303)) (node (node (lf 8117414157133615939732) (lf 3309933) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719513) (lf 114912858317001) (lf 9298240007368016167084)) (node (node (lf 10773096719422698307588) (lf 12483354682) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 4362592311) (lf 52232909905995) (lf 17249018073))) (node (node (node (lf 1450129) (lf 3244321) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 15302311990) (lf 3288703019) (lf 3288703019)) (lf 98531217785703672605851654) (lf 123709890961617)) (node (node (lf 101715631349897) (lf 3457353) (lf 101715631349897) (lf 101715631349897)) (node (lf 3959857203) (lf 138554572243056) (lf 3959857203) (lf 3959857203)) (lf 5436448837) (lf 8855486620552901755048)) (node (node (lf 10671579287) (lf 3539315) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 680003) (lf 7449927759)) (node (node (lf 88858040197222780681601030) (lf 2031751) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309487) (lf 1810525) (lf 7449862207))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 7382745150) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 12080783412) (lf 127004935774371) (lf 127004935774371)) (lf 864796144030826654) (lf 8389369947)) (node (node (lf 3422724115) (lf 3227941) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 138550679928886) (lf 4094009381) (lf 4094009381)) (lf 118211393167559) (lf 141302345474209)) (node (node (lf 7969822190145161576584) (lf 3342667) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3691405331) (lf 7315628109) (lf 61030211084331)) (node (node (lf 14966841503) (lf 3375485) (lf 14966841503) (lf 14966841503)) (lf 11584834533905444192282) (lf 6107586627) (lf 132507192090799))) (node (node (node (lf 73735) (lf 3326211) (lf 73735) (lf 73735)) (node (lf 31338833158153) (lf 92369177608216) (lf 31338833158153) (lf 31338833158153)) (lf 106115557105825) (lf 139103053766813)) (node (node (lf 3556974613) (lf 3211569) (lf 3556974613) (lf 3556974613)) (node (lf 4228259887) (lf 128655746220096) (lf 4228259887) (lf 4228259887)) (lf 1477224663142154308) (lf 15638241477)) (node (node (lf 102815008776339) (lf 3391835) (lf 102815008776339) (lf 102815008776339)) (lf 11437260579666835947542) (lf 6375989323) (lf 129758144315562)) (node (node (lf 123705863954585) (lf 12483338298) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860061) (lf 1540282755446259734) (lf 1657386792661942320))) (node (node (node (lf 630801) (lf 3162383) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 102265856147496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13356277955) (lf 6376087631)) (node (node (lf 87421443301523) (lf 3227961) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 131955757547606) (lf 16040452263) (lf 16040452263)) (lf 8560262138234951729288) (lf 128108608413863)) (node (node (lf 85837127663781805736280084) (lf 3359079) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339772715033) (lf 1712209) (lf 130307900350637)) (node (node (lf 6644097059) (lf 2031749) (lf 6644097059) (lf 6644097059)) (lf 106115557138589) (lf 136903762043033) (lf 811091))) (node (node (node (lf 1695879) (lf 3473689) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 126455917625396) (lf 129204227498147) (lf 129204227498147)) (lf 1026932878448541828) (lf 1585320401457348688)) (node (node (lf 31337759301653) (lf 3547567) (lf 31337759301653) (lf 31337759301653)) (node (lf 132504104607919) (lf 16107995248) (lf 132504104607919) (lf 132504104607919)) (lf 120410416439491) (lf 128108608430249)) (node (node (lf 6375612447) (lf 3408241) (lf 6375612447) (lf 6375612447)) (lf 136902151184565) (lf 132506252353743) (lf 62129856929895)) (node (node (lf 6641602578041397330052) (lf 14362402902) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341815) (lf 12765561280206010400794) (lf 141303956185305)))) (node (node (node (node (lf 1335443) (lf 141303956250817) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 13422362641) (lf 100617059360931) (lf 100617059360931)) (lf 35738356228145) (lf 6510321741)) (node (node (lf 3422773267) (lf 3309863) (lf 3422773267) (lf 3422773267)) (node (lf 11611234469) (lf 15302344762) (lf 11611234469) (lf 11611234469)) (lf 127007486173379) (lf 9445746397716005191840)) (node (node (lf 50031738740763) (lf 3391829) (lf 50031738740763) (lf 50031738740763)) (lf 33538661834773) (lf 15906480331) (lf 61030076801067)) (node (node (lf 53328528793625) (lf 3473789) (lf 53328528793625) (lf 53328528793625)) (lf 104466222637226) (lf 186923151409220) (lf 131407411994799))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218129416) (lf 105563317338136) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 9445602264933595545776) (lf 1135030266232520860)) (node (node (lf 810733704834072708) (lf 3424565) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7449468971) (lf 117661166649416) (lf 7449468971) (lf 7449468971)) (lf 114912455614661) (lf 130307497435301)) (node (node (lf 837756402579759250) (lf 3211615) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 7449862223) (lf 62129722712141)) (node (node (lf 123708011454621) (lf 14362001413) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311917) (lf 119311441649815) (lf 132507192107185))) (node (node (node (lf 9887797121271134814212) (lf 3293455) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 123156577386536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1613893) (lf 105784551419033653416149022)) (node (node (lf 118208171548823) (lf 3391803) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695688745) (lf 15302606938) (lf 62125695688745) (lf 62125695688745)) (lf 50032947060803) (lf 1071984270166769830)) (node (node (lf 14832345243) (lf 3506535) (lf 14832345243) (lf 14832345243)) (lf 35737953443865) (lf 53331750395977) (lf 132507057823949)) (node (node (lf 11208532131) (lf 10201653272) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401697948) (lf 136903761928345) (lf 2072825))) (node (node (node (lf 927837191354318982) (lf 3195163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 138550545711156) (lf 129205167055019) (lf 129205167055019)) (lf 56629748359235) (lf 1585320401323032608)) (node (node (lf 10330428900450345598984) (lf 3162439) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607913) (lf 131956831289446) (lf 132504104607913) (lf 132504104607913)) (lf 981897982156300482) (lf 136904835899593)) (node (node (lf 4228112407) (lf 3506545) (lf 4228112407) (lf 4228112407)) (lf 136902151184553) (lf 132506252353737) (lf 7584211023)) (node (node (lf 1368103) (lf 1867783) (lf 1368103) (lf 1368103)) (lf 4228309023) (lf 121510733373595) (lf 2072701)))) (node (node (node (node (lf 73733) (lf 1157563659344150720) (lf 73733) (lf 73733)) (node (lf 6715398561535624495238) (lf 15033171985) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11806208975238779568160) (lf 68725987057693)) (node (node (lf 10403094675) (lf 3457321) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 16644522042) (lf 12685025453) (lf 12685025453)) (lf 8486430125394151096454) (lf 7181492323)) (node (node (lf 10404369013426501156891) (lf 3539285) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11363446580124630417428) (lf 14832738501) (lf 13355938164155175485482)) (node (node (lf 53330676293661) (lf 10200743941) (lf 53330676293661) (lf 53330676293661)) (lf 104466155389082) (lf 186923151294484) (lf 1080995317645164718))) (node (node (node (lf 1122313) (lf 3211529) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 123155503644696) (lf 97318121824393) (lf 97318121824393)) (lf 9445602263833815416992) (lf 53332690034775)) (node (node (lf 47830433718291) (lf 3359031) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702699) (lf 131954818023496) (lf 11879702699) (lf 11879702699)) (lf 119311039013063) (lf 61029808365607)) (node (node (lf 1946378261) (lf 3375457) (lf 1946378261) (lf 1946378261)) (lf 855785096552431766) (lf 16040730831) (lf 68727060930605)) (node (node (lf 8265006124671624773776) (lf 15033475168) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187765) (lf 118761685827734) (lf 141303419314385))) (node (node (node (lf 918828892453732484) (lf 3195157) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831894059) (lf 138549740404776) (lf 58827831894059) (lf 58827831894059)) (lf 11953832472922519257092) (lf 123710025162959)) (node (node (lf 118209782145171) (lf 3162431) (lf 118209782145171) (lf 118209782145171)) (node (lf 62126769446953) (lf 15302656096) (lf 62126769446953) (lf 62126769446953)) (lf 12175256455500821782594) (lf 136904835916005)) (node (node (lf 12684861589) (lf 3441003) (lf 12684861589) (lf 12684861589)) (lf 101717107974297) (lf 101553310987325458780586000) (lf 139104127590605)) (node (node (lf 1351717) (lf 12080701492) (lf 1351717) (lf 1351717)) (lf 35738356244535) (lf 1794139) (lf 1876149))) (node (node (node (lf 663569) (lf 3490077) (lf 663569) (lf 663569)) (node (lf 1053944579064430763) (lf 117659958689846) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687883331) (lf 123710025179297)) (node (node (lf 101715094462601) (lf 3375433) (lf 101715094462601) (lf 101715094462601)) (node (lf 8855301943827497287824) (lf 16644915306) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 5436448843) (lf 136905372803241)) (node (node (lf 10805829783) (lf 3424627) (lf 10805829783) (lf 10805829783)) (lf 9150449853405433594008) (lf 8855446076609906933904) (lf 61030076833839)) (node (node (lf 56628540153895) (lf 16107044871) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405471) (lf 122060556427418) (lf 1711436585126035516)))) (node (node (node (node (lf 1122437) (lf 3195139) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 16107044881) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 123709890977997)) (node (node (lf 1677893651) (lf 3244331) (lf 1677893651) (lf 1677893651)) (node (lf 15906349229) (lf 119859653066816) (lf 15906349229) (lf 15906349229)) (lf 1646665) (lf 7181459491)) (node (node (lf 120407194837147) (lf 3473751) (lf 120407194837147) (lf 120407194837147)) (lf 34638441930791) (lf 1695823) (lf 131407411765419)) (node (node (lf 87046201075363972919820304) (lf 12080021509) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 33539064504365) (lf 1540282755446358086) (lf 62129856946225))) (node (node (node (lf 110512261243017) (lf 3244301) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 131951596797976) (lf 128105521160357) (lf 128105521160357)) (lf 6644342851) (lf 6510338127)) (node (node (lf 47832446984211) (lf 3506487) (lf 47832446984211) (lf 47832446984211)) (node (lf 11745452199) (lf 123159664394326) (lf 11745452199) (lf 11745452199)) (lf 128107668906181) (lf 1612349146650951718)) (node (node (lf 4093911069) (lf 3490145) (lf 4093911069) (lf 4093911069)) (lf 31339772813353) (lf 14966972615) (lf 132507057873101)) (node (node (lf 2885984291) (lf 15436128358) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 136904298930391) (lf 8892402629997261095088))) (node (node (node (lf 647215) (lf 3277079) (lf 647215) (lf 647215)) (node (lf 10994736881380318609451) (lf 109963242962996) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125907840344261) (lf 1008928926708908190)) (node (node (lf 7896026205551489900678) (lf 3375425) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106114751783085) (lf 16644833376) (lf 106114751783085) (lf 106114751783085)) (lf 129206509478091) (lf 132506789404873)) (node (node (lf 1302559) (lf 3342701) (lf 1302559) (lf 1302559)) (lf 136902151184567) (lf 123709085573325) (lf 9298240007368015970476)) (node (node (lf 95119098552483) (lf 12885426183) (lf 95119098552483) (lf 95119098552483)) (lf 4362592303) (lf 52232909840411) (lf 17249018041))) (node (node (node (lf 1712273) (lf 3277089) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 126456051843126) (lf 3020251173) (lf 3020251173)) (lf 98531217821735768159698950) (lf 141302345474265)) (node (node (lf 6789122479188201341064) (lf 3490121) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187619) (lf 16913465468) (lf 3557187619) (lf 3557187619)) (lf 6241787981) (lf 9150666052579047833768)) (node (node (lf 12819095707) (lf 3252619) (lf 12819095707) (lf 12819095707)) (lf 34638710399019) (lf 679955) (lf 7449927727)) (node (node (lf 88859811084653856798556166) (lf 10200743953) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309471) (lf 6510321755) (lf 901214))))))
set_option maxRecDepth 524288 in
private def p2444370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15543b3872d0f4132be1fd80cd066532b628a857099570d0c18183d7064932a64ba87cc96771a5c59d4baf80662eba653c2fd05f629c2652c1830b7520ae23a87cd10561ae2423c983108d328e22484f098a31f34628859e993f11ac64f485f80c2030c426896110bd328617e8312993f02cc2d240e581ca3102488c981122132763d08c8712cd21964c0886491f7260447d4c9b8d2e1dcc62d48c191ce2302472c0110132239264cc3e7064d325e008849101b616ea64ac7650e45324e1b6842c990f262c6434c9188d616ca647c475191b167c35c8c8b929a247a644c2070d99321e4c487f096cf25b44b54915922a2d9c18a4c8587b22002641c6eb0f89212e425806099030f9c401493f928224fa63fc72d0fe131f6008812d11c92d165a2871298f70e8c3fa4c7997a224da63bc1d304e931d65a5898698e7264c45a831298e31e5c3904c6f8cd231b63fa8c6b970624e2634c07b00f203441b2810698cf1d9c34b86b8881b10343344c6597d61c82631c76b0ffd2d465a8806098c306643344c5f83ae3176053831698b707dc35d4c598aaa199a62bc1f70f9a1aec415c82b12e922ee4c088ba929726044a54c5581a20d740834c5381a2041a628c91b131625d2627cc4f14452f4e5e98c40989f1f4450e4831906224842d14919817a168a41ac90d017a20d448c85a2988f311c18a4c4d85ae1e8a625c7650f7d31262bc858e988f2f444554c458ed21ffa621c63b0ccd31062bc8590987f084c3694c3d84261b4261dc4f10be5239627885fa906720cc4724c3989e217e261bc769186530d63b28c338c761ffa618cbb90fed30be1ee8324985b0d4c21b48b78c221fc2430c8b7132a2182615c7650d95128e2d284a301d9207e4c2881e985315543b487a0964b2c940304c27817a169227dc7170e2613ec26b4c258ee62f72611c0a306292e360538b8c98431dcc35d4c1f8dce1b2a41dc83b009d30761ea8800983715e460cc0a70b212c761ea838e903b207458e4c1788ea167a60ac3ad0fe9304e17e8c11814e0c52607c0610f02213c4998962981b095412c85e30bc2043408884d509a22c5a480c98312010f3e224850b08cd0f361e7805107991d562b6875498170d6c604c20d04990f261e583c8980f1e2c602c2110d99300e1ad833097c7124c5f14c018a2e11825ffc49117fe1b2c2dd878b0f1203640374bff8026124436586d10f16085a5fecad70b7e2b02557cbfd156216fc5574bfd8b86172455f4bfb8a2e119a5fcc78b0f852fde1a6803901e12fd631c8ad297e716d425b85ba8c4f05dc0c184328c4b189c31249538a7a14c43e145dd8fee261c41a895312e61c442ee87cc97e30db45f7c1b1020d2fb62e58692915b12243654893912622b25f5c7650ffd2fa63e282bd0f752f9e102833491fb25b447e4be58cae121c2dc4be38f121b2a5f0c48b0b6d2f7e3b28bdd87ba20025edc1ef0d99224e4c5889297b318ec5ebc3dd10052f564c0891c97a72cac2cf4bd1932a24625e7c06107e221344b088da979b1a5c5e5c4750d712eae2918baa970f007400c8b8690a324d4414c061105221424a3c3a3070523de4a3899511ed243e487898b12712f2617d899e978f1f7c1994bc58c6a16ea5e1c46b0b752de60598b78978304b41cb4bbf8e9e015a44cc83311312ef63be87fe912b260444a4bbb905a1fd23aac74f0f891d4e3a98754905b20b44574bb9905a24425dbc3f306652ed610686cc9767122c3654bb19752218a5d7c2c500dd2eb65d488e0975714943ff4ba9931622b25d3c5bd0b692e9632885b48eab1d5402b4869928221a25d1c48b0b712e861cc8390973f1dcc3604b9d916e265446f486d930621b25cdc8030a5e20025ccc061022a2124437c98510dd2e5e1ea8b958c76200a5c9c3d510052e463b787fe971f0bbc21a4b8d8af2164a44bc39d0fe920be417889697171f34455899512e52e2632d84eb0bf51d663ac8056970f18442cb4b858c6a1ffa5c1c98b13112e061068334905720ac4a44b7f8c72200a5bec35306652dee32e85ba96f316d45bbc63510052dd63b2880096e70d8c19a4b7189da17ea45ac83311692dbe1b782ef04990f261e4805696db2d544e24b6b906224525b4c91516cf25044594b659316243a5b1c6970ee61ae25b0c76b10012d7e23986b896bb159c348488d92fe22325adc381119b20d44664b598b3e14b43ff4b578036006418b48ff906223fa5aac7d113712d4e24586d096a3212c479c97f11e52d3e34b87cc914325844504b4d85fa0e8c1894b4b932a251a5a0c54116812d261388728968f081c37286d0968b261c5a1c99512a52d06164806e967f143c2fc4b3d84c20e4a59dc3250d7622f645e894d92da253259cc1f903f62c265848006966f04741c84b35825a17da599c0bd064d2cc60fb832496572cac48c4b2f905622b418a48219042028440f8006965b20ac4878590965720d448646258c4a015a594c7230e520a7c2878056964f0b140ea4b2590922c8e0278b21904220f258fc7670d752c7640d8006963713b43934b1981522c5e003804f1036260c41d4b15800e24244c1881a8e97265445b47498e961d2402b4b1387ce2002588c3ad0fe52c3e24585b2961b1204585c4e708992c26030881f130a2122583c84900c120b6416898c960b11243904b0381a216da580c20d0da1) (ReplayFast.packedGroup 6 0x1b2a4f8c035006216da06fc18501bd27b634b8c2093cf036c2db49d393c2274a4f1c3d907ce29ca4f0c803190232f24eeca83188a2a024edc7670e21275e0c0812e93a72a245eb8a70936f26dc57349cf80d219824e1c06700c619824dfc18501b901e603c801e936f1cb457249b1938e288c02b49ad81ae0cca4d5c07d0532269e1468722934b31ec532499d905a1fca4ccc053025d265601a80330da5262e390897f0ec52616542894303a60cc24bdc1d112f5260e53e836514712606276844c92ff1c84149872892fb06641a7841892f70a3c0f3497986060f5c1a181f7064a25de5ce841492d719ac4b587a8802b270c00a4973936225f24b0c9ab12f5256e4d28978928b26dc4bb4943938e25ca4a0c9ad12c124ce4d0895a91bb26644a24575937e250a038c9bb128101be4ce8932805f269c46e4023804615d200fc01f005d010600f80408087007c021401780e2005a01ec0710079005e0138016807b009c01e400d801a01ba005c00b00dd0026004806e802b27e400a497d93ce00524bdc9e1002925e64ed801492ef27b400a497393fa00524b0c9e30029256e4eb8014928b273c00a494393ea00524a0c9f1002924ce4e9801491bb277400a406580ca0052031c063002900d601a8014806700cc00a406780ce0052018c0310029013e46e804e800f2374003406192660182420c9611081209e4b08826904b2584412490592c22412411c97f1045231e4bf88c6910f25fc443485d92fe217241cc97f10711a864c286a0925726144ad4903930a240a44ec985113922164c2888490af261442b48d79306235a44dc9831135222e4c1888a90eb260443a4927931632a20a3c98b028d24964c58926919f262c4674855932a21520e6c9950399239e4ca89248127239c04948d591ce2352435c8e710d521364a0884c908b25044224921928224aa440c94112411f364be87cc90ef25ec3e6487592ee1f3242ac9730f99214e4bc87cc8d43250c350484f928a1a820e6c8810399051e43a8146909b21dc0a3409390aa024a422c85301250186427806090832134030404f908a013a41fc83f009d209e420804e800f209c0034825904a001a411c823000d2ffe0068bfe967300ac59c4c69806a32d2600c00d192d206e00d881a979b1d9c5e64b9f8d2e2e7a5fdc37319e115de01a8cb28aaf0dcc67342db86ba32ba062c029018901d603a82da85bb01d416e419b80e6066a0cfc073033d0676039819c85b301d416c41dd80360772061c029018507fe01581fe83fb00ac0fe42018056080223dc02d08f511fe016847e88fb00b423e4457803a115a01dc0770aad005e00b803a8ab701dc2ad455980ee156201ec017007902ae00c80aa8aeb0a3c676407f80fe32b22b9c5c718d100960128c008ae300945fd449d80fe15da24dc0350939125601a8494893300d424c4497806a126a232c035092d01160128464805f00bc02242f980fe15c2179c07f0ae902be03f857280430084057407d80fa0bca178c07d05e10bde03e82f6836701f417c407b80f606ca0dcc07b037101060178040808700bc02141b580f606d25a0c0351681036e01880da81bb00c406e40df8062037a10dc0330435085e019821681c300c40704461804a1182058c02101610bd603e82f483db008c0f641b780f606da10ec03304390866019821888cf00942334463804a118a234c02508d107ae01181ea83d3008c0f441e78046079a66bc07b19ad33be0108cee9947142c65143cf804a0f3a40dc6990d36001c0ee881b1306220a69ec1990696105a69dc15b0c6634e602a83d29a6f00fc0834d3589261b4a5a7c6910d1606c42e94975931625d45a74d338a8614d43e14d318f7a14dc3e24d2f89d61e34390496d86822cca4acc96d12b134b624585ba9a570b0c1c74d2987da2002693c03f0211344e0f2824e915f2604457495593162552424c149086120f668b877900c221244c2883d1a261ccc398804e9a4b116c2264d2383020e42690c56d0d21347e39f874100ad3476134838e908f211c0304d1b89be1c8268cc29304e9345e30b8d15876a1fd2689c7f30fe20ed41d98615009d344615a82b30649343e1f78d0d8c82200a685c3ed164934260a283149087013c49988429a0f190c2c0859e9a0b05643464d038e5a1fca344c6890f8934063de85150f8525ae4b5896d127933fe0bd843499fb1fd467dcb831235332e66587a099f3122c60f481f903e001a5e2cbc50ffd2c8616c804f1642229a67bc26f071d33d61cc838e99e71dac61948eb930a23aa48ec981123a168a678c6fb0b9e1fb2677c097029602ba676c1d103d533ae01f80fe99d3074c1c74ce7807e173c0834ce58c021fc24c4c98b13121fca0fcc1f90d361aea671c6fb0b861fb2670c63919bf1dcc3ff4cdd8c721ffa66dc271071d336624185b699af05d40a481b499a7334c35c4cd58df61fb2669c7c70b493346409856f0f85333e22d84c6999b1e8c665c7f319932e0c4b34cc7872e0e3c0a68b28977f1cac391475d8ea22efa3adc75b00aa1d72477c98311dd33161068330998708346014cc186060f9c1c14cbf9626200465ec3d914e5100e10983388803100c03484009977263449d86170fea04fc3344cb987de32de3268802996b125429985410f7d32ce1ff8b408c5718a43158056847b08fc11e84ca9963)) (q (ReplayFast.packedGroup 6 0x11e17e83a3008e2dfc4d989e9142a184463d8987119a0e04400880317360abc3208b5a97eb2fd440140479baa0f641f483eb05fa0e8c3088c7b131a261c4c888af11ce24fc5ab8ca11b3a358418a81d90142029c70986390af61ffc2f088750a521c34222804713971364483804f1396001a023c04709ee19ac0cd8879108e38563e889ee9c271f4456741698a521114584408982d2022408a4e1182d63802449c1db1ac20a14449822e80df002c03745a78016250a2c2c991127e19a22a7c6150a9d030e2d3859f011a030a041c0830b0a168a707c77315e138360ed83189c1718fc5098bab0c2a35043364e098e160972703cca11ac238160ec8b169c07161404485a29c030bf46b08315104e021443981149ba7059433445739a8e374c2b98dff9bc62b7a6fcc2fd131a261c4578875119a0e0c1c081cb0e1e097402481db1be7045405083189bb72e6c5adc2fd0746210442388731bb631ec3f986190c3620ec6b0828116b622aa6edc2fd131a261c45788cd1bf20e0a2b9c2fd0746184463d8987119a0e0c1c0880110060abc2b98dfa9143377454e45738c2231ec4c388030c7e190440083a305fa23341c082af0706264449f898d115e24445c185d7170e375c2b98a0313a221045838873022a02a418c8591037e37222b9c9111bae200c31f86410c6a20041578b95115e175c17e88a1067e0d241a6857313fe27346f945738ae6376c5398a770b8e369a6fec0a90631376e6eb85d71bb637745088df390822c1c4398df29bbb171c6b74ddb93be37044f248a19222375c40186410c6a20041578b95115e175c17e8ca11b3a358418a8df903b2029c43888731bb6377445085c704ba2de42da8d3d01a227644114dfb8c7e190452a8df58bae37d26fcc2fd1b3a0c546fbc0a1022937d63088c7b131a22bc48882fd07462e1c4fd8a21160e21bc6eb8df3822a37c60548def863216446f6c1d91b91375e2bf80a10b21374e6a38dd71ba6378a6f5c94d10a537a632585a29bcf173c37187ec9bcb1bd43f64de38fa22b5a5acc64b16b137863258bbc9ba7374c6ecc7d114a1374e1ec8ddf1ba60d3419d861118f626344888b871b7e261c4c8893f131a2f5448883e705fa376431d85790b46199c2cf8855005214826eccda70fc237626e9c61118f6264449f898d17aa22bc48883d907d20f9c1f582fd07462d5c6508d9d1ac20c540ec80a1014e374a6efc7d1154536fe3e88a389b4f369c2b98dd90fa22b046df8a7c9ba737846ef8a0d13be374a6f0c63b0af2168c6a680291ba5377e6ed85731bba1f446e08a7c9bbb27945088dd29bb727fc4e68dd29bb31f443f685c71581375e52a8adf07b20fa41f383eb07aa1fbc1be861118f6264449f8dd506760d344fd8a2115562a145208db90a4b19a43ff8667031614942188435108e0a5c43c83d10266066a6dcc3d51b7137563088c7b132224fc4c688af12220fa41f582fd074632846ce8d6116ae0c540ec80a113f628846e9c453142718fc5094453908e114c5834dd194d21da45354dcf814a03c2229c83b08a6207a6e6c63b1b41372e56e876915b537262be857f103d371e4238b071096208c41d860f08a537160e982729a8b0fac6a24dc39b0a2bfa5bcc8b916f20c9a6e0c3710b8e1fb46dfc2db01a216d42db8333066a196c36383f9001608625d6c39b175936f648a8c4097c317145f04dbb8426124c6cc4db98c76358c5644db795c62d4c5594db5864e2a12229c57d08a6163a6d9c7cf1b631f545744d43864e34446a180c49b5f200c1ec8aaa94272eac3334573941628042b98a129b5b1dac5524dab95ce1da45724da9954e1da45544da786e20d7c5154da583de27b26d1c5c3099534f62be869d10e92eb60538d3d175a0c52133c2670e4536862bc85a29b3f15e443a4d9d85fa0e846cdc0a90629366600680090065365e437889d04ba0e146cac0850229364e01c84ac9b2331145734b99855e2e626c7c6990d362c226c6c77b1001362e3c186ca9b131da4589460f8c26183c5914d6185fa35826c3c35f1ac536163e88aea9b071dac5894d81887e115a6bfc0ed10d625426bec8fd10cd35ee2be857f103935e662c8a3e9aef0344081447f887611fa6bac3eb100535ce29f82db0cbd35c625086669adf03442da4d6d833619ba6b5c1f503e62c222a7c54f0ccd35a652a8d5715f5359e16b84149acb0d746b1c0d1066535861cf8d5f83b60c4a100c22f045a06f4100497d85ae25f22c3c5890b0e043c5844d479a8e35763ea87d115fd356e4688929181a0e026acc3e71661355e16b8349082935562a084949aa71b5c3654d518a660be26a7c3eb07d22c925a8c111162d216e40f885b018511f601683e90ffe14b45a8847c9a9b01dc039866c9a972b5c5608637159d25e616b897891df115c00388ec8a43110c29085910b1e028425084fd11dd352617e89269a8f351c5744ced99da044a6a3c7cf15d523be22b88e911de207434d847c9a8b0fa442f4d4390ba212a6a0c19b104e21fa482c19b09b2241443f4d3f90f2066a678c3d9100533b64378b0699cf240c26c4cbd8af6168a65accb5159a190c55f4cb58c7218ec55e4cb386060c92656cadf0c022b4a654c5350a7e132264bc271198d15362a9854d1649308616182c703a92e7610886d293fb09c468f872293f3347c39049f58dbe) (q (ReplayFast.packedGroup 6 0xfa41f583d5148a298c7228e39008e1fbc40c8a6b1342155450289d50ed61dbc41488f5018629846c38a2900720b4c23f898c85a70e941f489d5140a0fac3b78847133e393447d8e0c81871dbc2aa8a0513aa267c061898f13222d9c49f8e310a9e353c39b82d30f51030e1f483eb13aa28143b7884b10ba211c3b58a670eca0f9c4cf83a51c1a23ec5ea8e4d018611ac6a989a50c2a392a726c76b14ce1d942aa8039095611ac6a98a649c97185c6a74e0d927632ec2a7883a874b0e94503c7370fe5268652f89a1100503965ea891101ca36824d0c3d507ce29641af87ff140e26843b2876b14ce1b8c36686cb0426085424284891c1a00ca724c66718d61fc2159c2a9056608b203ac84710962294446820100ea0a141d287f29c8b05a453787cf1c7111fe47d847e9c7305a45364e2d8b8a35ba710c1f71965384634d81f30d753826635866a8b0b161463d4df9854e08b26c0c1cb1c1135b64578314995b02a422a8d4e89ef186430d8e3d1a9d05a60b48de309ed284617e83a304a60f9c30c861b1a9e37540508d451b41283642188a307460bf470849df874622d44c987ff18f61fcc3b786190c361cdc6a749b38e6a1e82397c3e907d634fc6a7872f1b2d26a658387691c4105a627b8dd91c5a13dc023816916fe0e8c17e8e45100618d4320863f0c76184463d898d170622ec40089a9055e27fc5088cad0b8e0cfc5bc49a9805200ac4e689e5065637744ec42af85fa261c4668381055e0e0c4c688af1c7601844208b07114621cc6fc857f1b9204540ec8dfc914320b463d416987460bf41f583e907b205a44f189a9141a277c3088c7b131a264448888af127e094c5178a131a7e37bc4d986350c762282129c34d182105a61f3880f02d218d431d8e450c2232b412989cd13b237744f24cad93fe28246ee8a1084a70f9c31a86390c76360417e83a318f626344578e3b130e2334488863f07d20fac69f884b10de32b405080a9022a0e146b682531b92208c43a8e0b887e163a6b6c2fd18f60e8c1f580a90c7e0fa4420887f131a22bc71d8991127e0f646b64d81950628fc6ee8ac6995b38ec6f74227905a0c520b4ce4502d238547198991127e263445783d907d20fac1138dd50c2226ca113ce33132224fc71c87ff05fa0e8c4c688af1c7623ec48886111c16012c0548319044e07646568d811c9234fa6c0c91111d6372443a8d810b2932b665685911b9234fa705c2fd074622bc71d83d907d20fac7058e2b0cd105a67198991127e38e44c387ff05fa0e8c4c688af1c76239c46683e907d62d3418a8d6103b23854725860102d138e63088e389c970e8c17e88af062a02a43ff82fd074622bc71d83e907d602847248d3f1b2e34f440f4e498ede391e3e88ae69c8b0e8c17e834d1c66390e4c68e41915e3042719c61118f538465a68e111c6538fe11287a69c7b0b4c39b87a29c77006400d83189c7301dc039866a88fb200c1f58c8108fa35142d44e3798f631ac333454d80ee153271ac04905fa04f409a83191c670e140ec825c9c3f0d2c70f4e2d89ee36163e78d849c3715e42cf4e0d9b32034c1994dfb8b862c3a6fac8e7126d37b61a68c231ac22c8a6abc3d90736355a6eac2fd073e38326dcc53909e12fd671685f289ef011c70d87ef102e102c52a8adf17ea0cec1a6833f150a36e456984f716fd36e656f861118f6264449f8987119a2634457891107460bf46dc880310020e0c1c08b9b0c820abc6fa4db9948228844fd89c515be0bf41f583e91b7226cc50983190b2237b469f4bf595be29541d182fd1baa2fd43088c7b130e23341c183811002200c1578dfa9c5f02a462046038c0638ba718c55518b20504336472f8aa21cbc3d04e2f821a178a23fc4ab08fe364a716c1810bf138ae0cd884110fd38a605980ec9c4f083c19844ad807212ac23f84ac9a130bf46844e258db22eca5ccc2fd062a0e0c1c080a102da2e62684c3a11a11388e2838b229c43227412e4c2385fa0e846114e1f85fa2eb270ec38504a21c8a70dcdb115fd35b62a68d6c9c3316d40688a40808f011c4824e17874a1fcc14083809a7f0fac1f48b06995b2eac29684aa99330c0c64c4a4f87b227a2526c80307d20fac3fa87f10cce284c1d28501164928565ca880314c218d46ee4a038a120be24f4c39d0332105a4e8cddd0b8e29641818b789337281c004800d001624ca482ca6d0ae71f445324525899e1782023c57306fa351c3f78047120a293c50189d1149a18045bf8c7b07aa0fac1f483d9131a26445248911127e18e419d857b18321492482c0470ae60cfc1a6890513d229ec56f899b146d27a65bf8a7915a628d44cdc99b100524166ff8047069a0d2419f833b0ae6351c1f483eb07aa0df43f784f70c2231ec4c689871322239c49f89e90c721ffc31c891107d60bf42bd88750bc2178c294870d088a04342c786690cce13f448249e993d2285453c8a9f146a14944cdc6351bba32d227bc3e907d60bf45698cad13f628842bd863918f626344c3899110ea239c49f85e10bc61ffc294870d088a04344148841120e21fc26c819b09ee19aa023c57305fa351c1d18047149e280c4cd89d1149a180431c8b7f18f60fac1f4898d130e22bc4738ca1062a1ffc0b4c57b014221d42f081c102d1011e6ff8573008e351a4d9cd4d142619a4423813d1a7d) (ReplayFast.packedGroup 6 0x1e7c397825d1146227c10080608e5f07640e1822a899f0a5c03e40c39a8e0e8c02384cf15f627144fd8a2101861cbc656882d069a29042e08ac90c9a192c4d4cdb5135132b651089fb138a0e8c17e86431aee2b244c685c1115e2ec61298a40905b1cbc51089fb138a0e8c17e88211156094c5ad8a410c9a1704564472f944227ec4e287fd105a1cbc1a68a410b96170455c8ac90c9639344c6898f12222d9c71e84f7189232b46204a118152353a416c3d907d20fac51089fb138a199432386431a7e211c56488790b7a170455c8a411afa20b4726472f8ffa28844fd89c507460bf4508898d131e261c4578b67119a2d3418a8d6103b2094c6ce8a410b96170455c8ac90c961cba508c3d907d628844fd89c507460bf43328c7b0fe60e9439a8e4d0c36192c4138ac910fe16f42e0819f1572290423ec0a704a62ec45fb40c38c6a11f4061834d067e29045428d450c8628426a2cafb067e2a141a68a41144227ec31a83a31ade2b24326864b1a8a36d615788009a8b28844fd89c513530e8c63d87f3074a1cd430d8d44818711f457d8a2113f627141d182fd0186191c3248d77131a261c45788cd169a35841c08759100207644d44d778c92191c63d83a50c1618346a2cb23177d030e57d8a2113f627141d182fd1042237c45580c3062a094c04e8a4103622d6c0b6864d02e20e0c56488d11aee22ec6da4b5b8eb2376a410c3a305fa23341c18759173605b45ad447d95f618d41f38a8508fa0d345208d45131a35bc4578ac90c862bec1a68a411a8a261c466898f16ce26341ec8aab03620f9c54287fd144227ec4e2863507460bf46b78ac90c9637542bc885510421e8439a87371363353c71f83a0904315e44fd8a211a7e2b4c48883e907d6271417e85470d1a188c30f89b104f637c427e8ded0b2a34f434f88209be334fc17e8df11a9d37b643782fd009613f42ca80a11b2e04540e583849bab28844fd89c509ed351663d83a507ce2a1451089fb138a18d4725864b142335bc564447d95f628844fd89c507460bf423e88ab116a23344c98c7b0fe60e9439a872d1a8a2b4c3238a109a8b17f41f38a8507d228844fd89c7138a18d430d8e4b1076192c44d8ac9174a16cc2f985f701ae112c0858031070a06ec12e447d87b22aac1f38a8507460bf45a6831503b202746a289871baa190c23e4dd5919a0bf418a809d1ac20f6455583e7150a0fa41f58a2113f627141298d9d014229040d88d771592192c2bc8d3f10aa365c34e881e9a8b35841f38a85144227ec4e2863507460bf463d87f31a121cd46a7864b1592094c70c49df87021c1c40044cf9a8e011c6d78e4f15f6200c51089fb138a133c1a68a410b822b2448ec9df0af20f9c3ff8c450ed61dbc6ea8e4d014226346a2891c899f37b41d182fd099e094c56485c11481393e6a3804715f6200c1ea83e71c9e0cec1a689c5144627ec5108a8514820ccc0d880d11592277c2214e4f87ce0e8c17e8ded062a027454284cf08fb094c5648a41036235da100c88d004e0802221c57905fa1ffc622876b0ede375404e80a10212351400f849f1c9a26345ea88750b52110c23e4e4d98f60e947254dd59a7e0e8c17e8dd5063207647258c7b131a244443a8595087e1a82725c61b0c32353a508c60b0c1a353a267c9fb1422160451084ce96af2e0c3038c7a899f1ffc3b78b4d03b2358417e83a3062a2d5c69f8d9d0142181c6a7881f18f6133c70ec98711ce1782508c9fb14421ffc3b78c4507d20fac5a681d91ac20bf41d1831516ae34fc70e891b1b3a28446cb8c7b1c8b23544c94e1d85fa0e8c18a8b83119e31ec6848d969bdb0e8c17e88ab116a23344c988030ffe311463d87f3074a1d943b78af70e561cd44e289fb1442353c09d8e1c9aef0d746bb4d9383621a3a608c34b18210b4e1ec82d288c712cc22384629afb029c1a68d9d1bda067c2a8845517ee35f46c9485190a2193a71cc7cf1c1b33c45564c23807215e4053834d05fa244443288af10ea164c07683171846358422a843f016e38126fec44b0a7212526b4c7ff188a1dac5764d67921200ea62ac6590cae36621bfc37f10012efe5838d3f1b0d28560538bf68eb30fa46c347578eae1d62502c1b106ba10c24eac8ff1165274622a84a6934306c42e08c54933f00b401485a492671da440046058bd21784088810d0c0a2c5a1d0c2fd074237f23d4cd6f14e512b62e08d6e88ff2eac29584aa869f0d2455543439ade2a72169c39b1acd088e2de8b0e81872aac1cd8d68808f011c0b48a4514c6391471c80c3101e29741ec82d30c6a18ec5308611112e264c5c18833044628a46ee89d106862962169c80f19e22972111c34f149d030e71c8e450fde05a450289d5133e298c5228047103229ac06186350c8218fc31d8a6105a6297c2aa89a11b0e211c414847f11ea26344c78b83117623ec5b388010eca1da43b58a6914ce12b45148a1513a2171c52c85b30b6a0c0c24884930166033c065832b133624cc111826d177e1ea26c3c771100126862aa863b14c218fc3208635140a27544cf83e707d229644238ddd145200e423f898d11f612ac23587dd0b6511fe1d2847f1076185439a87f088ff185c1d387f485a7170c2d985b50916121c2418a670ed620041ea83e714b20d7c06c80d71336389c49940c390061ffc0b483e714b2)))) (q (q (ReplayFast.packedGroup 6 0x2512449c5f70bf6056c2868056904300b459186b481731d2c42a8327064a1a6405a80b916711ea61d186070f3f0c545b485908e5f05f406d46b58a561ab60b98b068d430c9c158832888db160c23685a489ef08341b1824a887f1bcc01f84c687431a5c58f401f9a8e030c023843f003e2ba41be87ef079a204c1f383d5138e288c54283a11482172c2e081b106ba01e421a829705ce0f440ad815701fe02cc06680c909ee261c63d860715a6182c2b38653169d182e005800d006113de56485791572204c5e885a30b4a18d42358475169e2bc43dc87b50d95007e57480c3008e0df46a387ef087e0f344098c4f07ce0f5427b8a85003e29022edc1b1021111f63238bbc887f351c06180470bb610fc1d08ae8887f0f641f383d508f90e861d183d907d60bf433280a704a622ac45988b516d6264c63d87f30c321cac1d083d91556204c51089fb093e15bc2de86eb15921eec2bc87650b2621543ff843f08ae192c4758d3e8bb72ba41ec83e707aa030c02384f708fb2aac409847c89ef351c1d183d907d6030c17e80470cca038c0538253138e288c55588b50082264c63d87f309ee0e861d08ab88b0f1184358452d8f061b3227bc813189e15bc37584cb0d5a117c3dd87c50eca0bb402b81af170a1a4a23eca85140a29021d0ca21069a22cc4348b6d0072141c5fb8141033e21ec4498b228687108c3aa42d38c8e1ffa157c6431581007e0d8835d086a0a5c1e8815b02ae1a54084856f003d09fe2b6869484bb111c230422585da10ca0e5c57b0bc5070617687c08187000402e4075837e09fc12e405d9bb2295202cc3191bee0e12013c1c103b900066a380470cca030c03a8e47004e01642e685bf0b922db417e83a308fa00041a689cd14660e8432686431351000617e83a308fa0e84000898d130e22bc4668253070620044e68a3302da190c157400187460bf463d80010c0e22ac12989cd146619345ad405996aa20b41d182fd1c2a01644c68987122223341c083830eb220045cd816d0ed21dac1578b070bb615ec43a81cb1c161a8202cc05906920cfc70a834d0c6a31ec1d28d770c32186c591805d0c9a192c5df405d9b7e14b43d48a9c80b320b45aa83a305fa01641128b550002237c45582d300b9000663d861b074a186442188a307461fcc396860705fa233441083810eb2000412e405d98f6186c1d28b550c32209c49883a30c0e016417e866504a60c542c5805d1c022d6c3278383005a00a44688bd50b4901760b6864d02e20e0c46888bb064e14b46ef405980ba016402f86471bb508964c68987115e23345a68d6107020e0c3ac880103b205b43b4825d1146385403040279c8e01d41d182fd0cca1ff41a185cd0b7e172423e8027069a27344cb83a11c9a34fc4c6898f130e24444578b67119a13dc71e82251bde1cd4508402785fa0e8c23e8b6d0742161c45988b510d2264c7268029004e273405380ec8b0f0fa41f583a305fa094c6ce8b4d062a35844e681d90142392c7268bb908a50e86325852b0a462abc519803904a62754255434380ea391c17e83a30b0e26344578e3b130e23344c78b6713221ad41a683e90cca38544168dbf044a1cd439b872d07420d0c3238d3f1a9e22740548e35021a21321a1c6650d6a161c4c6898f16ce261c4668e15105a089439b873505fa0e8c4578e3b069a1ff431a83430c961cbc4d8434387ce0f646df852d0686278a296cdbf1022369c70943a18c6a17f4296860a844b0bf41d188af1c7624443fe87a1175634fc27b872f0af61e7c6668e3d044a0e84591479f89fa163a397c3eb07d220a449a884b05fa0e8c4578e3b0ffa13dc69f89110c9e15e443a879f09fa1cbc2ca8d3d0d3e0284411479f85fa0e8c71d84f71c7a37c2397c04d1bd91ad63fe83e907460bf45aa8e15105a161c4c6898f130e22bc5b388cd1b3a2d3418a8d6103b2028435a872f0f421cd43968d4f0c8e2832397c91107d20fac5d584528d6b0bf41d188af062a02846b08d9d0c0e18645068d3d1c0d161e1f3882d1c2a2d541ea863506fa31ec72685fd0c0e192c2c3860b87b2377a2c3c8110d1e06a40d787d114fa2b3c560835f0bee26b4097452d9022364a221c0a11c0d080646889de80eb110c2e685bf0b9201d440182fd074611f4100834d139a265c296420185fa0e8c23e866516da08044c688af04a62734296c91d146511f603989ff08fa283a100cc7b07461fcc39683a504021cd41f58cf1104e1cbc43f8029004e27344f2819f1b4203bc292c86b124501d61d182fd13ee270450f8a3f158e2adc1a682530af2308c01c88b1115621544c6882f17a2200c64087ff0b3e0fac1f483d90d6a14b403a4443900620b472385870ffe1dbc62287ef0886181c2bd8e15130e0bf442a88e70bc2111426687ff0eca0fa41f58b07120613643e884f513162b92221ce150b0e0bf41d1898d115e38ec292834d06760f9c67887d11546287451c8acf102206c42218da68b0f20b45aa8e150e5d14961f483eb07460bf470a8b55105a1e7c4c68987115e23344738b4d062a35843ff8c4503b21dbc583889d04ba0e1409b80851646365c40f860b0b0e1492416c7d114351e7e1d187f30e5a1cd463d83a516aa38541008b911a9d1cbe63d83a51722392a100c3e907ce0fac17e8d09027622c4455882f119a0e143ff876b0ede) (q (ReplayFast.packedGroup 6 0x2bc25d7cc4f175d36660058d989eab21ac48b4f5383ae113c3584cb387ce32ca752cea50b493d4631c86010ccd3d3e22484609e9b1ccc3988b249e970e8c4ce4f49814e0d0418a4f478c6a2e4a7a2c63f17793d0e1d187f29e830f747674f3f84e21c8a79ec20506613cee00780209e730bec1944f378026125279ac76f0f4d25b617d896c9e671b743654c878c7615e43088c870b3d126e4fb849b09913cc63208f2f87c2200a796c9111cd13cae0f681d49d2f0d2c74b4f2986ca0372793c63917ad3c9622584649e4711d46694f21900605bc2d14c87990e246a78fc3b11e3b186c3fa4f1b8c3211542c74f19889e165278bc5e10fe23c3e2668f0e9e2b0f545ba4f13868a029c1d682fb132e3c12788c7711a512d665e88b589e1f1cac3904f0d8c0e029c785cc151e132ee47344f07873a1fca291c5230a5e1e82782c3dd16653c0e27685f296031b6c5804f01869a164a77fcbeb0f853bf643c819c9df7063c3344239867208e41994ef9825a0e5277bc6070fe13bd62bc8c8e9de739fc20b4ef18c2231fa777c12d0bf13bb6658861112ce2e0c63f4eeb99d2085a774c109020e02540704c2b98561ffa739ce730d7d3b9e264849b09953b963a2845d0e4215042264ee385de1ef2770ca7119362a4a741c3351d060cca1e0c2710e4d0efe1df83c100ad2c9e38c829d164e331a6c3c2a71b0d3b7e3f887f50e6a0e9c41d4edd85921024035879499db146c0ad80568bd317a42f0816b027633b276dc6e111af082c366454f87460ecc1f888d7107504fe2a786670cd2152409f8b249417282c0058009001a256a76cc8011736059c1548b069daf15bc40986949da71b3476986ca9dab121401a4ed3890a084c01a4ed1809e257c39c4a01815226ec4878c4091bb2804005800d00122372767c2fb067a0c924ddc1970c2619a2449c9bb112531564dd8c548c1726ec305475793761d5a50cc9bb143136ee4dd8dba9b3326ec6cc49fd937627f264bc9bb192d01964dd8064938726ec4e149f9937627e2031c9bb00c500c64dd803080cf26ec0334033937600ca4f8c9bb13e100d64dd8034932b26ec4ca475d93761d72315c9bb0c55331e4dd8cc69a3f26ec68f475393761d4a1e4c9bb079118964dd862480af26ec02b4b2993762ca23a4c9bb0e913b360ad814f07253b2e14782729d93190c3ff4ec782a210ca356c5230d593b160e181fe9d8719341f088049d8302ec32685a29d7f0d6c1f98cc49d7b0d6c19b4ebb8b92379275cc0d906653ade37b87ec914322845a64c8b8f1e322a75acbd11aed3ace0be80dc9d63190c6224eaf8f5a1a42756c6e117692f6e3b28bda9d5719742da4ea988ca16ea753c5810c86305a752c0b30671191605d86451b413a6601c8e989d470e647354ea1814e0c6a72dc219058e396a74fc77310013a7624384c49d37159c3dd40eb833203aa74cc46f09513a5e3088e350f96306274ac3e116493a4e2bc847514093a463088c489d1f13ac3c2872089ef1b9427b4e8d8be63a2e2a1872082cf05940b388029d13029c7344e8786ba03445db4e8581a217045d24e83858a0862740c2d7075a333273fcb8311c139f61ae81b1085939ee0f783389cf30cc419c80d106f539de2fe87f09ceb1d9c3d14e7385622002152c2b1054939c60e281bd06250a9615284149cdf0c1c2bf89269cdb114458b4e6b8c0e1fd2734c57b0c0e1642733c5550f4d357e1d48d5e9ccb0ea418982830829024e05080929cc709bc1cb4e61910e077272fc52b0d7139764708b831829396e15f87229cb317042da4e5784de1ca272ac2c9080d394e45788bb10660c4c19282211c9d394632188029c9f0eb420a4e4d84ea0e521edc2fb067a0f6c06083269c0b076c7024d9b8756366a238c64b08e2167a725c803173621425b0c3dd16c138fe1e983909c7718dc48c4e35875a029c3088e34894715e40538593062a22ac4598bd110d2128a48ac0a7122a306a71ac315115e263460a48358af6306c32188349c3316fc2da486181da218419449c78c76288a4ddc9bb0fa2271a6f2c80f1bc9382e10b86cc9c03085c369458d8b1a129a6fbc779108d37c61f7832702e2200a6f7c12b0bed281e1d98a069bdb1bb43584ddb8c72200c2f183d51bb3042c1c84dd58c321fc22edc5cd0bb5374e21e84d69b6b2efc45f4d938af6364a6d3c63d1ba5365e09585fb0e3e0e5a6c9c0a70f5135f61db838e9a1b0fac6864d778c86368227fc4fd09fe31225c8c64b172135861058d4585c60b2a656c20907f20cda645c26f0e45311e36586d10f16085a611c76b19992fde29280ec8fcf11d401c80a70af222c445588b311fa2f445b588690956305c2c88bf70a8e18d42fe818b0d221f9c346499d933a0c525dfc881184d2da62bc80a7188e24625adc64317ad2d562bc8c1718f23162597c1991836243c3344b2b8dc6125258fc17f0bf52abe42a8986944715e450fc9191656306250ec17b036d28663a3874500ad283e0fb8699065202fc4114a0d80a601443b04a058b4a322c35e49ff88ea00e435e88f791ee12aa4fbc6f50995279623b84791611277e2bd85ff183127564c687f28b2715e405389150b2527362b784c88937111c24d49c18ade1a524d8c14f072926a61938997965e22e24a2c39105220e5a49ac2ab0386096a48ec17b00f5237e50c800b0012) (ReplayFast.packedGroup 6 0x363a840c51b0e4141fe02b84e513f141f6391873f1a3e0efc7e6507b830605f41cb5079858a101a83bc17d013203827e3c05300aa0f421f2c8131f8d0f8e1f183e5160d41d60b880eea0e707d43bb86ba84ff204c13f50718a22145c34a4deb8d2e37aa837c2e320db0fe421a506b85de1b8412650698f0a1e1c7be50678f821eec15b828d0dda0bc25f6c56f17d941161039044a0cb1b2c36986db042d035606a85baa0c71b6c3664b51821a2d4280fc48b203d41861628216a0bf1cb4740505d83020e5c691829104e9416e1d18f4320b339141c1505781a241561ae8336a0a70e8c681505180860912827c0cd066d41362488034a0970eb420b5049892615dc1fe83ff1eb1411e76d86d0a08b1b6c368504381b20fec19c503389260fec1fc9032a0831244369503f87e60e4281dc20d06b61b8481d503d90d638a419c503b9ec2330a81cc2bb0f8140de26685e09b9f064c6e7503581ae16ea819c00b205540c63c7878d1ef940be3e187bb05320bc2816c887107d3f9e2768fe6a05712442498009006940a60a9807a92e70034004800b12e5136e26d85450a221132813c24d04960a5417a502580a60544811c0af0d19408636682151159407e37386cea03b14cc24a501b85e231a27eec6551fb940662bc8c50a02f0ae403e501586de10bc21882e902aa015a6fbc77b1bed274627f89d0a0270d745db4ed98ee61a5c6474e658c0e179a1e3c3c7078a015a441c5f70be60494272805684430eb415284150626399411081ff1106077235bc3dd0d6e2002711c3ad11c626347278417162230541428ed90282388a808c36506c60102807c3c31a39247634a891d0d1535563668d550da109b6136800aa01b084c10286fe8f6f1edc347500b87760ee402b50098db222b2803c4d11649313e1f98330964f313c5934ced989e33b2449cc4f112531566278c548c17313c3054757989e1d5a50ccc4f143137066278dc09b77313c6dd49fd989e27f264bcc4f192d27e662789f88017313c0054009989e0022006cc4f00191d76627875c8aef313c2bb462b989e18aa663cc4f198d347e6278d1e97ff313c5ff4753989e1d4a1e4cc4f0791189662786248083313c0204043989e010a5a0cc4f1681015e62780569653313c5944749989e1d22802c573200729b4800c7d715d13ffe2be857f16713ff6627838f072209a409280569ff71b7c3c484890d9d3fe66278b690012003400580350d9d314e1b08c529fef0a6c0f54ff586c2358a2d3cc4f001a169a7f9c3dd1551037e2d880de9fe31a3c3498513015d0efe62783be9fdf16cc2dd85c501b53abe3d58eae80df313c006806e9ec3313c19a86d11ec21b327f6c14f1fa5348e0c38d229fd70b1c10b4fe98022003c233805503d53f9e3938721058609ca017cc4f00160024006802e9fcb0b041394eb786de203c75b4fe38a72112c2774fe18c4617da7efc01309d209d27eecc4f09ca015c311811f0bed3f6e37286cc96a71b9c5a94fd981ae0ce27ebc1e118413f56034806d092a004406e4fd382fa3dfa7e8c3d516ee17ca7e7c6d50d993f3609283949f9709a43914fc98cae3d9a772c6f91dc9222e4098ee29107222c4414fc783621a4a7e2c6f90f891fe662787f9038218aa7e1c0d500c53f063e98a649f7f060c04d4e498f861ef42a3872b1c91126e24d8241989e09040204fbd86e6349a7ddc7bb140714c45014fb987ce0c0c1954fb7818e018a7dac7e10fb61a2a7d9c35f1f6306140c383329f5f0a341784c038412300a047c08f02253eb62e18f248ae71f4c2b94fab840e092a7d4c0d50252026a7d3c5b308d62d8a7d2c5bf0b653e8e6428a5a9f4308543664f9f830e1b34365853f175d3e763b98a689f37073c6a281ec8b530a6c1c7416f8c9a200c0b785a89f33313c27684e5024a04b402b8b2700c9303e47388030ffe178415a8529181d3e5e10881d49f2b18d46224bef86e22fba7c9c47516c53e4662786f50ade17246f2868b06e20dbc0208f8f93ee132422385709f1b1bd42e484c29f17296c1818a589f1314342784f878af23e1655787f09f0717ec2f9814f025d3e0602886329eff02640974f7d989e00243054f7b8c22181c5664f798196008408444b5896a12e428e4f7784d60e3a7bacf750bf617cc0a785130c653dd6298850905e53dce1e785fb0be6053c7b8c5170c6537ae6f58c669edf082419840eb814e0d2c07541b9836e06e40a8803f02093db6627826f198d3dae0ab83d29ed30dc42184f67890e16ca4cbc99716653d9626384c90a22119a7b1c72b0e4226da7b0c18316813c1601f824e9dcb00fc1264edb858e2da26ccc0d90b692da66278d988a431f1c290454f875a153a00fc309003d000610f80008f5315ec3d44169861205a23c9c3451e091e4617d8b688c5f1e4403687928c5b18b4029862e8c0b15ec302454f876a153a00fc21f003d279601689e48f530bf43d440c38612030a6b5c02b1ad538ae26d8ee49b270bf46c94b6986822da2039c0731c5538d61a58e349abf0d246af46ad8f163b6a03bc0770d591ad601686b4995b0d6c6564d81850236026e2c2bf1b893c9629c8f249d970744765472f81321cba7afc4c70a66132a7aecc4f0016002400685749eb7313c0058009001a2582456c8ad1eb13ace04c8eb29eb3313c004800d001626527abca55041a))) (q (ReplayFast.packedGroup 6 0xf7453f519d84ca015a8cdc271072d429e53e8aa307ba429a8ccc00b232f080c85c517fa17a2b8c5758ae714a22a8c57290890ece0b5c875917ea32b18d484a519395e22b2457b8adf23231dcc619518f8016083c85c518d825619542fa4c7598ea340a85cd0b90015462e1e0806723131c848a38796a30f340c4c6894b07422bc28c2c6a7079d25e68be87cf12f1456e8ad80dc939f01b44e74d69a13635a28c0caf315fa2ab45b08a86a1fb030c5324ee1a3022a5610a833092f31a9c8be80450df62a548588a9522fa1a9c02286e30df61bd42338053079e15c457789791dc229165228a8e9dc30d7c7704979952a45f435380450dc61bec37a84bf08ce014c1e784bd0ae22bbc638897923023b861998fd30bf12a563e9917c948f26344a58a7d16263b82522c0c314d6299c6c18a5892f33f4452380c321de29ac5338a4514ba25e452c4a47948e2a4454a8a5b151243f45494c71a28e3a3463851838746094a8c0c7e906ca24728bfc9670f45421e8438acaa2934524579517d8d4e2ba28bdc9ed15ed45e656f8b95159145de3b58c84995707dc6555175a1de453c52d5173819a3df28b8c6510be52aa66788aa90ffd292e05e8c9892631ee421a48db8ee61a5c5b189ed0ffe00b4158852b02e6210449888db0c9e0fc45e58a4b003e297a8b7caf9158a3a4456d516d803e29b28b5cb691efa0cda8b4c72d0f45459e54a80c314d5459654980c314d1458e04c8030a2c3011c546515f95220f64552515b830a456a8aeca7b0c7629da8adc17d0be944ae89588009d1b13ac746515985be0a82136c26d03a93a2e01880331d7936b62758e8a955336b4554402f9eb633c40175157852e0f42828c35b0012082465682e3019241428aac4eb0ca617ca879c7231db643cc3cb5153870205ac08a51518d32381a142c7a7050a1e828a7c3ad151121260a688489d8f055c763427380a2048c0328272a17f42fc528514d86062a125cecf59173a265204ac0950061452e40189dd07ce2a4c6228a94a293184456c51478e420b0c3935145951e2c4c53e51438ffe45068a0876b1506320454a51419522320453f513f8012002c038426384c6019410181d4a27b2b2c5378b8d148544ee0ef81d4a2732a5463d8a6aa26f04a4031460ba266182a89acaed0ffd44ce104833106720d8486851318ca216ca897d01914d944b6544912b87ba29c2894c1a91dad449e1d18384a24b09b43914267823e04a41338056a2472f74505426784ce018a7c5cca71f15448619983310062083c7be511f8c6a2bdc66f8af0a23b1e2c17390b2a213085419c460b8012182c5b48338a1e32a641f38a869fa32a645798af9150e1dcc5894f47951e0f645514b7795320f645564af5801204ba577c6a716ed2bb6577876b0ed22bb2577caef0ee62bd25bbcb77221243c47a38fd10a2e11a437183d5214d446e32985449e8f1a9c7a3511985820aec1504e4d87fa39327a3cb7722123d1c878c4490e4e42dc582838d0bf6061c878511796ca31227a3cf47222b0f546d58800a22709a4393511195ee2bc45428c2515553d1e7e8851708d21b7c5bb910908920f547a385fb071a2c6c852510f80164362886cc751799442e5658a6f150e25b452151099fa21a9c2b85107a16e09a4882c7230e4e13ac3cb510383063df2880c379086d43fe57b8a5515e22bec5558a6d21fb1cb43b38e8096ef1a9c5bb50fb8bd61c842a18796a1f32a5c63d8a6ca1ef188c02b50f58cfa1512204c06b081132c657b8aff15be2ae45788afb20a6332465850ada15a29aa879c1d500c9417e52a8afb14da417c55550f18a860032877c3a3073a2972876ca8f112e2a8a710c8bb152e29545788e21150940e61649038881301b420450eba17a43b25bbc3d516ee3f441e78571002243ac2fd50ed97061fc457550eb829e05fc09750e98dea1b8c3cb50e7801214ec77742219ce20882829ca9715ee2bfc57d905314d9416e17e905aa1cb16ec2d985c70e5d437657b90dd15fd3b662bc8ed89dc32a447708a46a1c71e547ac4f4f8a163d3a870ca9714da0bf41c150df9516030c53050dd95722b7c5788eed15f5436e17e839b070530a65598ae515ae30a45734f9d9f3a299a86cc65b001a00244f850d7891a00d286ac7731549434e2238494a1a3026406e50cf95f21dcc57950cd93e2270a700c6e51c01432e0fb83a0a0332a1419e8aaa829711d480c4097812e052a864c7d32161431e46a87cca18b26dc3f94999808a11a40088998897b12f42888468a1872a8c1d68a64a18316ac24a50bf85ae2a8a85ec9b715d542ee16290b984d6075285bc2c905821c8a85aca55152e000453650b390261f02858c047151d052e0a5812ea15f011c54c494785fa251a856ca6714c229a45e68a5ea15704140838151004142a634b86ba9f27252c5728ac115c63e4c55950a7a1462002852c8011c1f383c57b50a395ca1dcc57150a18dea1ba4022509f99be2b926b4cd6915cd4276565863b15c1426e8458ac0a1332b6431d8ac2a12f2b1c31d8adc956f2bbc23a8ab6a12b2b9466f8ae2a1272bf45658af9186e2b82848cae50d2e2b8a7e8c6a71fa1423e1e0862f0a894236564863b15bd3f461e78fd0a11718ec56b50898c222b5a843c611157d421658887f10c222a82841c51108c1363e0928157072902e605c885507da) (q (ReplayFast.packedGroup 6 0x2bdc564908d1db11fa635591930d561bac3f485f31e4a16ec2d985d501a244423f4c6ab0dda1f5c40b87e9185234ec1c8838f029e18cc02a851320ce0b0c13a8ce91cf11fa62fe8af114aa2bfc57b8a8522ce326a355c7e90dd61bb44cc88db234215b42fb81250d56015a46dc9990fd21bac3768cf50fae45c479285f7081619942eb85bb01661cbc18e8a2115e2295455c8af714da29041a68039014e03b4433894d11b63a7a67ac5c103621eda4ccc6eb19ea1f5c4e289fb14422bc457f8af7155629b48528ac907c20f7c4cc898d1bc23c7c7a68b1099eb1f5c3f485f702561bac8b88f25166a1bb42dd85b3016617041bd80db0d5233d40f78331071a0ff40ea8f7d09ce00c267acaf114aa2ae48028af714820d3c4f68039014e35fa523c29b07a51fa630f862300ae1bb43f48a470d571f5c3558c2987aa4292355c2ed1026402c77084331cfa06a44a2838f21a2099414786ab0671291e3eb861f0c46015c37586ed148e16cc7928aef0d521bba523c61f0c46015c17688132016465434085c107e644023f4caff0dd617f43f48ac9133226348b290049333291c578847515711fa63eb86eb0c3e188c02b85fd133211ac7928a47131a1fd486f8c2907aa1fa2614caef08d6291c4c68cf50fe92bbe2fd812d04ca098401a848d097d291e4a584b29333187c31180570dda11242d985bb0cfe19f42e08999030640e42038f7d01ae0cbc35491a7161600c24ccc37b0bfa251409685ef0e5e0cc40f7844d006233a41cc87f5131a252c8bd8af08fd346dc40044b395e22d8c57b44498892145c09784b322f91a9e4c78b67185112fe006812b0bf512f6054807288c72a145898a968787426c8de43378b661704600412fa2fa1f3c23184490a2e1a9c234917d0df626642338013002212fc25e83cf078617f45778f730bf6188c7e9812f00d601a40ba918904321a4c3f48811066e3f445768a4721d9118e22485170d4e45f44cc8467097a0f3c23183c30bfa2bbc7b985fb0c4604ac02b91130c5e151400682610c5e42f484890eb15da2b8c4a489670d7607bc16582cd0f462b9a8e2caab075a29b2355c6ab0431465631186810cfe089402b517f952e3214555516f8d0a10ca8b3c949170629b48b2cc151555437e5348c15154d3b8640982ed201610cc21781b106f130965568af315f2309454349d7806a00c42dc46ef85da402c15044b38dae1b8c23443c3a2fa11242f6851715de275c328865b0cba3b8425f84b30dde1bec2db8f7d2192437c1e18624a1bf18cc0ad83909dc3112428b86a708d12cf6805839293af45f43e789d722fa112428b8aef0d4e2cf44e7846708d218cc00986fb0dc6014487d82751d9a3b8259ec6a713ae45f422485eb0c6a145c2b88a1d08d2451c371913493af45f4224851713331ba437a846892f333c455046ab857e47121e1c3c3167911264bc844922fa1f3c2f986ab232a25e42248e8d22fa437c4eb86a713321bec86449d7a1be112400886a7097a266425f85f913ae05243ed8694933301a44cc50df8c6a287486291d91dc31f4c77050c58cb619740064ee1808e437c8b29167186e2a326b4c5430f292876329865500191aae3558ee112f211242fc812517ea465431a8e8d22fa2bbc6b486a7143a43141b18f6ea18b200c8498ff2943b01b43308a1d088e004486286e322fd4316234807900aa1f843f187d30b6e00841e98109071e036c6c8c2bf066135a62248bf5001a196c3538d690c6a11245fa800d0a86196c2fc8125143a004c00891db0fc21f8c3e98333066200848ad821902121b8c03c46ab9dc225e422485f9024a2fd48ca86351d1a45f45778d910d56474a849cc4515c9364631a800d0a86196c6c886f11ad31b946b44d918026113c8ed835f06621a9c10c90930dc611a402a8275071e0e64862898d122236448b751db888e004c7009134a3af2b1c5418791147d3b864bc844917ea194c0068e8d15de45f42fc8125232a475c2248bf50ca600342fc81250c6a1a9c25e87e1226a3b848d551d98dca44d28ebc6ab0c6a474a8eac38f056e10ba8e9cd9115c91aae355845d22b3402c8ac8056a3a30b9c2195195a2fa1b74374897908923a348ca4999933217e20a5cab31582052c5714a818ffe1dcc5404da5929a36928e7c2ef06b610b23dbc7b70d1947362bc8ac8a2db2a5c852916d14a9472e13a91c9857e0b0c36951c795021ffc4018773233d471615c82a0a3870e6415051c1877245628d5c80323562a028acc26122b146fe54283dd155546f65518bd714f946de7ce877315e60eb455251a58af2305a8c2c28d071d428629a85430f812a065538bd715013a365fa8e8d228e00324bcc979230a17ca4bcd17d12f2469431a90a1226946d65408ac50f2228f24bcd1b712f246148da50a1a14245f28dbc97915de46dc68e8882a36f2bbc4bc8cdb0d4e46dc7778070a3770f042f8919aa36746d42f8919b0c6a0e5c134826f00ae055c8dd91b321cd46ee2ba8c63002946e68c491b78be20e428dac5f907161c9a8d9c185013508fe1028331047e07528d8c6352269461e13291a7071e07bc1cc8af715f6461c57f51af82560e5a8d6c53f0a861b4a8d5cc451fe546a685c82110015469e13281d4968b1cb45a28d02a34b1b5c3718044a3470194033806321c53fce7f98a82a343204c5a7519f954a) (ReplayFast.packedGroup 6 0x3b628dbcae7154645dc54751b39caa262a8d3c61f0ad21a2a8cfc73f223d46661f588069f9b3f34092919585820e428c9c2fd10a9237e00688dea30f402c1fa8432a2fb18d466f517b99e22a728bcc35b1e7a26b47455171832a353a8b6ce8f22cf459c0054fe780263f9a8b3c787224945961b681b1086d456e276897ea2b3275c06585b4a2a32a4444b8aa4a23f13941e0511189ca056402b4fbf98ea3efc004510589da3a3c73c84bea20304942fd50ff825a31d45c483970cba09bc00450f78782336c272900a8a570f7c295500f8efa11e435c46b589da1ad2484d00b1ff901be004806e8ab324242ac4cf7a01633da312d00f0c4941461df8ffca01b324435e4f1d8c4a220a74ac86d103a045c049459b876a3c72295cf1f1d291106295859b088211ea7bfc353066139064098cd383622fb2658c3bd0ff52d361d584168d5305d40a4807a8d4b15bc2de868a89670fcc1c74463816603ba168c0d7090600d211fc56d00ad039e3ea80e6847319542fb412f8c36186441d40e78fae43dc3798ab915e204bc3528aff05a22a5c57d876b08c612cc5368cb1047e2b2423a821f063a28844fd8801190a1ffc3ac8de107aa0fac5558635211a210403088c91152039c3958c670d520cc411c900d1efe3a2c27580d320a1039e1d182fd0ed61fcc611898d05b222bc5ea894b05062d3418c8cd301ce0d42658c3a305fa28844fd89c506760d6c1b08aab14820f644c2ce411c4508fe23190f709660c7457886a515f61dac1688a97025e200464287ff07aa2aac31a89ad1962261411f8e8a996313b46338f030bf6053c50c44b38d4a0b442eb90f70de61f5c55c8af715e22bec3b58a97144227ec8298cb1131a19944a584b3179a44d4400875908e60fac428446395e21a9457d876b05a2118a87bc6a505a22a5c06187d714d943ae0648030a1cf1a6435c50dd8a4614ac4b4894b16c53dfe8c48c710bf601ac3118f7e9d0b396c86e820f22092ec62398b628d4b1f5c16886a50e7a3a3c37586ed15fe2ae454b8bb1008d3886414890b0ab52ec65368a9705fa0e8c52a8af1003e32544578e2117622b24742833b069a0d3c52088010eca1c8c86e833105b642dc2d34e8588ea23ec457891105fa0e8c51089fb138a0c546ce857913a202848a8887497633a145d84e2194aa2a1419f8e20992b23441c0880104a2325286ec1d31cb543461d182fd0701283e34d8a0ea0eb059c83a4df983ea37e22adc4a9095613f42ad508f8c9a201a352c7d7211d04be352812ea11f0b44376916c85a31a8c1685057a01640fa82ac8030ffe3fcc3b5919e9fc32bb44004fd186720cc41ae915a9f030ee4149c293071d39f609283d299f733ec60a4e778be211340324dada1ce2cd2168c7d505a1250e2668716917b0ffc1fe800a8bd707dc64d82fb117a30ba2a7c397059604ac00542d18892153c1688e77128636b42f590b7030e169a73bc3c104e21bfc27284eb0e46078c02b8797024a42dc8cd494398ce39dc4a145eb9b5a462427685eb09ca46cc8dc4e77825a31d459a85fb220e42dc27284eb00ae39f40044c6789da1134390854123111bfe1e0827103aa13ac39182c70f2d0b463eb82d08d6b120c22642d18a9e2bb48d88c1d0dfe1bcc2a782d10d6a07846338b35128635fe2fb85f3024a138402b4c679d52437235acc1718ea4374092812b1d52015c2f984e109ba46644a142d195e22bdc34b854f15f62bfc3968a210dfe2bb41be827b03ca461c4a2812d0256250c6bf838f07320ee46818ccd168a2aac4c682d112961aec633913510021ad449a4d7f84a2098438985a712b2139c4c78e770be531d60968b35128a0e442fd8ea902b6143431946ff8a9e46c42a78b0d0dfe30a60958c17928a305a586caed18391bfe35486fe8d6b227435a46ff8a9e1bfc2248af115f62bfc57b90ff0e5a30a45868f4d182e049402b8d7f217207bc67483a1073231d26bfc55d09ba17cc8478ea908d6121c6bf4f4d877233a48d34b0d961a305c09681251286015c27085f3089a3aa423584831aff2b7c6438ac8961b0154028894522b204b458685a688531a2c214868c982f224c1c84b0d961a019a2a7c54f1cf23a3c3758d7f15e22ae42d386550cba2b7c5648aff0c6a348c1cc86110af21fd467d8c169aff153c3758d7e9cfb060c7a64d7f9afe3a3c73c85a7025617ec2728e7d11263f747fe83d522f139f67478e790b4e04ac13489451e2a1c8a6bfce8f1cf2169c09585fb1e4a39f46528d7e8b4f00242d34f4d82b2026a770cea911053b6685b8cf69d53187c87b4e998b820f9273ece8f1cf223fc09585fb1e4a16cc2dd80cf0ba939e685b8d0a8b5316a40f34dd39e4a16ea6bfcd0b11fe04ac6cb8fe1128a41fa685c7871ed923fe0068f7d1d51236e1f990548d570fd48e8454fa23e1bac355854f11b62bc23f4c7731919153e3eb854e839b076417f81f30399153e3f486ab0dd61bb42eb89c513f628845788a5515722bfc57b8a6d15be1a5c3b986111a162a141f98d7f1292253c5c1895511fe24fc68b88b70fea3a7c3ff8a130e621ccc0b9854f009e0ab44838d650e2e374c5208e9909ad35fe57b8af1096627b423581ef0b66415c2ea4d0b867e0bec0fb8c9b19be25244a8863f0c822e0c4608d17116e0c9439887331a1533d6273800c933301547c048db9572))))) (q (q (q (ReplayFast.packedGroup 6 0x293c51c80bd166622fc44085a508ea126c5594a4f8b9217345598a3908ea36d459949e9901a15bc5f6868b01fa3e3a24dc80d0ade1a4c34581551d5201ec035806909361f143e187410f31156e5478369088620343f689e90b9a172402186650fa61a24571857307460bf43cd89b913de2ff451c8ab314a215e423a803904a63c041a68de1116222ac22884a311fa215405b855b0d362c52344c2ef049a093c0e78ff703d610dc14e868893d30da4221880d0fda17342b982fd0fa643bc4dc89ef14362a8c51c83d913091d8619e8341145d165e4558c5c86d31d842cb8a6b06d227a4924436994d62b5c1b48a99155a2ddc5279237152629ba527c35923010da65358ad7151e0da492a923686d30cec1ac836906d6293a2cbcae30fa6110c3b08ad70b2e20643f692510ec229fa535c3672495165e571859715d5269684e87fe8b2f1d843e990b114fe26943b08a8f0c22165c535876b228929ae7c58a6b150628fc89c83a30682390a4d2c4430b8e426490a45978ec2184454790b11bba4324573876b134a26344c78991137227bc50d8ab3147229944888b67127e155405388010b2e284c337828508aa45c2864c5c30b6a16cc8ec80d9090e120c1fc913ea133173c01f8f731eea132a53fd23123b527a619d8af32292457c8a889e9170637742e3836b1f162de453f4a939c3e0dcc5214761952642643b090c924ae0d641b591f70bee170c39785b4949f18445518897131a264c45d8833149e28ac6558a26a4a721d47114985869626126b6cd6d1c45493619e8b78a1332a4c3e98761219249442da85f7242a33bc7e9814924b12a4e92687618fa6492c56b90c90ec2110c40787d315262bcc8a48a1115864264177921d986a39223b0c443101e1fb42e185f70be647dc79285bb01b23f4c029805110920fe47be84eb0a7a14c43b087ba9527110c86487d30bee17cc54986111a8d2a4e9298d4719ae042c407921d151618ec4018cdf0ffe0f545498765086a2124176907ea43b15cc407921d05fa0e8c63d82ef130e10d446683d50705494e2b9880f1a8e2a3c085804705fa0e8c63d82ef130e254c466838319820f5453e82db0c154326864880f24a61f4c3ee87df242a16d47f6850d0c6605640aa9259951e011c6938a66a4a74324547880f2445432686487d324a6110c3f69257951e011c92ac37314cd494e3e9924d24a3171c533524f97723a5a926d223151d43263e984432192492e1b790b0a193491c17790c893d32a445798ad9154a457c51d91511cfe27a2924ca91213233c45525247a48a491c31952458a364912923c15b02aa10da922c5130f89487e67780fe8887039c3e7844296ab035c7414a6795462a3c5328ad714720f6470f4a11808e2a42221ca11243e299c2218a111522039c5aa8ae292ef25dc76752439efa00248554a1181ce1f445085241902217340d883711fe201ac77452398d2e20aa5aac6f10185284607392390df6110c5aa921706fe48845088aeb13a315cc54789b913de2b9c50d8ab3158248c423a8b9113a128467da9155015d27462fe8ea918f609ec4c6891111f631044e88a1110010dfe5758a8f217a2bb45728ae715660dfc5604b5581ce48e437d844316aa1f8490a523f930e1fda91ec00114a148ee9189144a3ef17dc2f98f2521c924b691085f722aa02bc8fb8069125948e6221921f246f43f45475235858a0872919c76b15f948c63b58ae6a45f2044217522d95322b845218aad14de2ddc70f51f9a3f2290a915c51b0ec52d565aa8aea91ef23dc35c437f8d2e2f344a48b8312aa340c1bf8712a443139430f85f2a3e300248f84b5595662b9c56b908921362d54560518395ce2b9456b8c371581110e22180e70dd22b8a221c44301ce1ba457547e785fa460a221c0e70dea488490b86e90dee26e44f78ab314362a3c5288ac10af21f4c53282fd07461f9c51c922715463d1c1a48e23122222bc43a8f1b062a367434c8442a44f489c49847e78fce094a914c88110ed24c640686f50dee01e41b881b10b9a041c3498ee9030624c2913c35f0dea1bdc03c81b10b9a041c08487b70192188c0105225839e00ca911caa3213633c290ad2150b69488607386e90dee2a3c023921f8fa6039a90ec7d3008d486e8488ac12146426c77a52198022036a90bc5bf174a48562d98f251fd9484e14a829b08652d3e2b6861f169d484619f8a6c9fdb17cc7f685fa865302f41a38328a41f0794150505987ae387a4d4c0bf014226a27c3c6111f0d3c1e181839d1e0e0f5c82c4d9f9b3e2b22906c53d09e1482e0a68056a413296460c8a2aa40f150429e844d00cd48167548fdd0be5239634c84568133026447285fb0a1a17da4edc69713b5480e275897ea40313ac4c551ff82f2060c083443b88761ae2840c4e5210147f6174842ca3f7146c2f951f99596306c53751f78bee1a4457ac17502922bd28fac50d0bf547ce68f8e8ea3e3002c0068070a3df2acc57191a5158143b684490eca3db06bc34851eb86da10d28f4d0ef0fe53a362768e8ca3cf032c01840e781ce2ba28f2c2691df1478e15f81d3043947860c28660a3bf318c57d512b825a019a65fccbf22562a225cccb9b173147761ec839b05fa32528edd09b0ffd47662d9848306b6474e4d68f3d00e124b61fc91328c3b013c496861ca3a309c40ea51b98536) (ReplayFast.packedGroup 6 0x34005894089530d2c515427380b209cc25487cf153112a602c82730c6a38e2139c27308871f4454742738c6a45ec2bc8aaf12f105c62c1847718a101661ac844315e21524139905300b22bec54b8ae90d2e1f5457f83a315ee1a6c34c840b05fa2b244fd8a21138a0c2485a876b0002360c542858d01c605c43958f43131a22bc6f0875910020fac69f884b103e231c0508351062905c61d18b1901c628844e28d83150a0d6c3b582fd13f62d3c55c8b9102e2263464a87f30b36281c39a8d4e82e311d447d894b02e21afc0eb81ef0d62092c227803709512d3e78181b106b6172c01f868d1a4e2fc42b180cd012a3df47eb9124963315e42fe86231d521fd450c81e5131a1ac4488844f0b1d163618490b5152e2b245208a4f244217f478191550bee3acc65687970b4e099c08f8a1880b32ba434b8af70e7a204c54b87d515fe0e8c17e89fb14422714564830900b222bc4c68c951bc243e42cd83d507ce007c69f8619150a2954591835b05de09ec2178755086a054c02b405995d21a5c57b873d10262a5c3ea8aff07461a6c34c82fd159215e44fd8a21138a0c2402c8f53148206c46698ab9169e11d478d8de116323c0c34885f708c2151c08586b103ae430418c90f90142207c69f858d1929430617e898d130e23346608170963317f475485911bae09ec58c4059921a2444466898d00b1414e1ac8ae90faa0d6454b82fd159215e45788aff074621543e68875130e22ac46a90c120a61fcc3958058a24f0ba40f28e94a0a70c2482950c186b22a5c17e8ac90af21f3446a88551156261c43a8ae915e2430439e80589ea7029c5c68f530631016654b83a305fa27ec51089c50612175c3f990f90b36378464a86191a9e34fc1f58289050221bc02c50c186b22a5c17e8ac90af221544c38af113f628844e28af707461fcc2cd8e9f1bc21ccc3988d4e91d32564429427384e60d646d8427386b223a457f827315553f9e22f805684e70d64578869715ee1a6c34c8a9704e645dc57d427386b22ba454b8ac90af22bc44fd8a21138a1cf46f091dd122222bc1398fe70152186c2c84fe787360bf48528619190a375c678877f0c9a114a139c73d06b22a5c2a4827b1d523f9c64292210bee48143b2805722da09cc39150a5907620fc40e888701420c5418c834903b923a61ac8aab06b22bfc1ac8a9707362b242bc82fd10aa261c3f9872b10ea0f6464a90a48a930d6454b8af11592110c2eb912715d2430420585490faa18f657d869715ee2ba434d869915be27ec51089c515fe0e8c30887f507c626344c88a19122224fc0998e911bae207443c88e90c7a13f42aa84568a93102c57487d515d21a5c57b873d15be27ec51089c50bae2bfc1f1c61107461a6c34c82fd0af21fd4527898d130e26444888bd5119a24fc74890ef1bae113c40e8823103e1ac443c88e910e2075c31e84fd0a42115c2d281710a9202241f18946a24f0d64864d0c9152d43be05486130b2143660548590a1932b7c5648579155e351a860c3591c87390c54b4985875a261241ec77b10793b7e1d28ede9f373e6c0f5499785f6265a5aac00f16a941ce32e90d8a0df19940b44fdf830e3f7a732c57b1cc9024e1808092949b3534526413f9a9a04fa344c8130d113efe0968fbe8a4300b42904977867a25da7cdc0231f3524c64988b328bd70d242f5433789220cda82ec3f523a9409603491329fbf01a482e4f9982b2409238ec71d1f311fe640987f89f23203c7c84b2784e22c9a500c6131401000618480008ddf01543774fbd8d2e41ca7a5c2fd1e95024e2bf8092839b1a6c0e64273824a09ca7d6c2fd224d3e3e1ad906e9f1b15bc7c64dbb842a36ea1a2c40b06893c1629f90c09e0301b47ef4ced853e33b2557c2fd0c222abc63d4e9586da3c1231ec5791832199c337863d03353a3e31e81910cd1390e555908d19e11dde3bb81fb215136d639e8e8e86b31f3c1ac4cab8b6a3eb42dd42d18b8616d416885b2984f1f1469882f897730c548c988aa975b296453d8bad14550d663e8835896ef096427d4b159db60932549d1491476293e63d8a459772306a30ed13d0a061872251c0bd06821dac2bc8c6308ea128c415864d184e0ecc1da86990d36246c4918e9516ca3c6c41d4997814e0d044cb49e98b9e3ef24e8cb1314f525c62e6897086d717341b587ec92e30dcc3f6492d87b22a4a1a2c761068a28a242dca711e2628b22c6c8af11f6163418c417188ea15e44578bd510ea0c648d285a50d321a6c050817110b5126e44c897086ff05540c4435986b22baa1b4c80d0ade293c3f64367901a17243f689e909350d661b4844306b20d9c2df8b15102229121b3c35906d2110c58a881115c62a3c1b3923b0fa615cc1bf89d1125a48f21b3c8110b921fb41b3836f21f92cce40885cd06e21fb2522c7ed06be0d9c1b78a44962b2b8c1ac91b695270e7417e89848ab711ac2a384c286b30da4406855b06760d641af8f9106ce0dc490b8f8b151e29f45608a6514722acc05e83a309450d662ad8369101a110c1ac85bf0b6a485c2b78a4f93d21a4c345815502ee01ea1acca8f0ab6293c1ac90ef063a26e44f78a1b1546260c53282fd1e8e2612527ca8f15c60da42ad833b088626e44f78a1b154629f41eb8303149e0dac1b98a6514a232ac541c8bb1c45293e19d8ac10af2)) (q (ReplayFast.packedGroup 6 0x36c44f387e50fc238346798271001e1bfc1e08723244a13ac3cb82bd049938368e9820507fa409a4f3c00f0192325455b8e0d23ee196c32e846513cd3836138836323a6081445e913b0cb6220a6d8c07119fe43fc0968b890fca1f846d7827300463fdc77c4daf81ae0ff41ff8b6906692cbe3f784ed165e2adc78185f9218a049413787290592365e1c78d4d853e0f4a67fc07121fe04b45c484650b6616dc32e8f7d19fb09bc85b8ef918e30a7c59f43c39b0a1fbc3e880c90b8e0dcc63883c317ce3254679cab719ab47dc669c63520a9325613883c10e4613ac7928797059246ec2d94be781a22f9a638c4ed165e2adc78185f917ea431467781b7020616c44c0851908d10f0e1e18070985f171c6ee8d6307fa41ca558c0c9165e2ac413886ff07821c8c0f684eb23721e5a558c5c300e20b4483983fd21fd2a4e6ee80d106ca358c32d88bd1d05283e5d783348787032c09685b717121192113c435085e054c0da40c981922a4a0a5c2270fe903263e987d115c60f0c61787cf0fa203240a58ad6819303241e18c2f141e32543e88c7124362ac264ac3f306be0ccc1988b4f1d66305c1cb8945139e31da638ca0f0fa246445724a0f8fa22b5c1e18c2f0fa21f3c6388ae302972bac308880f029618ec17786f72439052e30889b913de286c5328a7d14a20bec31d833f1bc2288c6198cb914721dfc4258b4f23de052c49188c1141d31c61e180c907e60d7c19883331212014c02a873f223e41fc72d90690dee29346cb4c2f8fa22b5c5718cf315cd0f0e3e983c297e32b8c5518a5115d62b9416b876719992fa65738ae315ae2bac5598eed15c92e5e1388b9720fa1e14005812b072a467c1df4bd38af22f4a5cbc78704de41f25b5d08100ad2cfe3b1922b167d2cbe2768c7118ce451c87d8f7296330afc123499f8c7618442bc8c15165e26344c8891117aa24fc6eb899f1b9a2f5c7478d4d10bd2b664a2827492fb0eb44be447788ee439a53fd0770209281609283968d6f0bec19e86b71521184e17d887487871f441e141958c260654334452581d614946d0402d805a00a40158a0487870f0c53f4ac789da12fa561c4ed0e5129fe53f8ae2956f26649154ab59a4625147b5809a811b0bec1ee833d1522343c1938801173602346a14a9b90061ffc1ea8765192d2a4617d83dd067a494a1e1c7cf15360f0c29d863501922a448f981250bf234ec5c9839095370f0c0648a9111bf13ac88091f28de30bec7c243c38f9e03241e18661139e348c0c08185030e34ec1cb89450bf20f4c029815701361bc21e1c7cf019226941e188df13822a46571909b213d237e5b48f7d11be25cc5cb8338938339e43a08d1f110634ec7e641b7836e054c7e649a580d204ac2fb85fb0a1a34ec4cc8633072a05647df86f18cee13c400982748cef13b4138806287c7173477440c9819201648014273849e092c15c821c819315cc02cc0590c6a00bc5788a970192195432985a701ce09cc1f1869715d22bdc8ef863d90260b9c39e87870f790f8e07382fd15922bc46cf8957131a36c432a86530b4e18d457f91df074615e46a4891b234a2ae44a489fb1442271440982e70ade33443e287650f0e1cac4038af70fee1c4c30c861b04aa403c6a74273805e016454b86351b5d03260178a9715e22b242eb827315d2032420580e70faa1a5c57b8ae915be27ec51089c515fe18f439e83e284e700bc86440c99c8600be02c8273005e110c32986550c6a270437887cf0f9219dc06487d118c62b9a064c30901921f44021830915d62b045598a390746469448d8ba904a62694528467790220c242e48677018628461b78cd4938318d43e88f4710051ade35b8c2e805f00bc378c7d115c500be22187cf005d1ba62e489c0805f016401782728cef032437a8a10805f19543298635005e1ba433b80c30de21bec5488ac08cef204431a8b3301860dbc3f686770b92010c548897305c610d45d7824c95230bf42bc8c5118c62ada374c309005e0bf40648a930af221dc44091a515221ba437a8ab2952328445484a938fa22b02548c57910ee22043e891ee942317242b78eb713e7010477340c990222ccc0d883710b9a2d3c37b80791dd2042408380c91efa008417383f91d8d269637b868986de1a2475b402fa2f615e417e83091c1a21dc42a8881130e46948f4802f0e56269455489bd901a1bd42b78be8934b33c454d458d9546304451c427380b209cc3e789a515862b6454887c70c6a0c248a48af314222a4c71b8c7b0b1a263455a891117aa3a44250859e934b1f3c22189bd163218d44d28309008e18d44f9858d0fa22b1a4f9c7d113e52c661848b6b0dea2c625b5c7cf0c6a0c2456386e9163329340234ac795d642248f783a319f92936407836f05de34cc330818719fd27ce5759089149e28e24dec4430fa2488a4bcc7c300ff01fc3de427380b218d413989f315b226f45618a910af20bf46a4887510ee24e44c68b6b21de1f3c8a48a4d15e509ce02c863504e62c644bc89a598c62b1a4bcc443163218d43e789a512f2318c56e49a5a466269258ccb1908852d3e1b885cf1bc92c6618487cf101e18d458c8abf1596421c71b80470a8e0bbc37b8efe96331f4456b87d115d625e62bc8aae92833acc199458d8b9e00fc37d8ca90cc206140bd85568b07162c18a45498012) (q (ReplayFast.packedGroup 6 0x1e5c3e8808d1477197432d863523e20fd45f58f6c8f2f1f44064808d0f9e0dbc06a8aa523ee1e5c51d4aa58fa2032404687cf06de03542e186fb1ece37942da90990e5e305c1fb8a0f87ea47c23cbc0c9011a1f3c1b780d523ee283c2f5c7d1011a03242f58cff04e20f0487b872309d60fd43cb4aa181360eec0584a498682317251dcbe9141f203c17786f7248d270603580690256018c25f82750a1a2cf22f5c0c91ee6035404691f7156e319c0388405a1fe04b41fb83f5171223fa0d9c633024a17ec65584ed0061035604683f30f9e03241af8bb701b226b41988d630fa2035432d85b122d63b6c89082b9057e3db41c78397201617c466b844d086a11644078be881ab035404683f30f9e1f441af80c91ac62edc06c840515d60cc40d99091182e335c0f78be9101e10d421882e70732402c5b48e3509ba15844c6894b15c640342d785450eca1aea202c5c305a23d9c713800a8367242402a84e51106146c1e08e5a81ab0324046835f176e03641f989ad066233546698f3d16d23a2c273848d0bf617cc09287cf0c66144c28b851b0a8a2604317880f05de1bdc3e2408d811a0d6431a89d30f9e1f4c2b980c9011a0d6432e865b080a42bc07581b301aa4582075c0d106ca03aa202c0c9011a0d6432e865b0c6a0d8c202820917260cc2202c40522d5160e1728209049903ae5078d6281ab011c2ab8a2c811b035406487cf1476023431a91c70cba196c31a8a811b6217ac54d8960811b28ec3e787d10fa615cc06485830b8603ac06a89c10b6627ac6128ad708d6038c550898d129602345528a7314922a9c0fb8b9e811b42442cc808c954318446174a93a32a0e52540c4ed218a1e1c72b45eb972643fa2c1c0d501921f3c2b987d30fa228ec5758da515ae160c2e385ea94771f4407580c915262a8c3e887cf15d615cc56b8611154228e2513c3fd1a1527863e287bb057a0bc22f5c0eb1bbe3a141ee85eb1f3a20022f5c611154228ec51385eb1479155e3088aa081d7032406a80eb0fa63e243e78cf319fa18d432d865d0aae278477f8a8115e5155e2e187d306e600fc92182e5036e3b942ab8109057e032c6c7802099fb1f3c2e187d319fa3d9c2d985b506e6269424180cb1efa27c417282031dc93bfe77f8aa519be2a9a7c4c0c901aa03ac2e187d30fa21f3c6798f8913c2270431a865b0cba2bac77f8f5b20072e4c68549c193823d9c2da89a51ef93e263e785c30fa60dcc01f8f8913823d9c4d292429f1300fc32d865d2486342c1728baf1dc933ce2e1836319aa33cc6698f671edf03647be4cd993e2036c66c4eff97ae3a163088a59154228aa075c7d301d538d684487f4898f43942fd40eb81d61f4406a87cf019238d426385c70ae6160e8488c2514fa2a8c17d83ad07ba0cf45bc8b831752249c2c187f4811b263445d89b913de286c0468a7c898f27842638c24985f30bc5514e358f9e03246d2cda50c6a196c32e8aa31b632f5c4018a0b07aa342a6d2c9c11b49131e2638aa29543493c60a44c794fa28e42638a6481d71f4457180c919e602cc06a836319a61f3c3e98cd51b4a2a843e880eb15ad33ce66a836316e616ec6558333040a17ec1ff8baf025a435a66ac36319a633cc66a4da591be269447f4cf386c6334c67940eb954603ac3088a39185e26344888e9714c930be60a8a6481d7433c5218a6f15f2200407583d510ce36941984aa186c62f9c6174a1783ae09224f5c5b30b6a279c2438db0878716cc2da8f25078527864da89eb142e2a845708a7b146e298c1ee82fb1309131e17d8e3485e71324263851105e5035674280d506b218d48a0880593c244b44024e8581aa3a14747c7d30fa248da742c7cf1032032406a83590cba196c1b187d119c647c45f48209066a0344021833105820aec16490b70e52091414e85f1167d06ce0238a8881ab032406a87cf0366170c721c7d117d106ce06a81b30fa2429a6d8c72f1b5f17ec7c485f699fb16d47b3809919f906ce06a87cf103218bc06487d117d2338c8d885b30b6a0b4424380d9117a002c135820f071e06cc1654ce386c6338a231c4630b7533ce32d865d0b5a2da45b941b3852e06ca66ac65b0cba443a669c3fd1edd32560f286b093cf16cc2da844b07871cbc2fd40d58fa6035211ec3fd07fe47c206ac23d0fa236143f780c901aa170c67983c300e2279c6698cf30b6a3d9c67e80cf1efa2cbc55b85f30e3a17da597c6ff1db22ac614d81ec93cf03242e18ab1156e390c2da8f670be617dc06c871d1ef9035611e87d11b0a1fbc0648c95165e035403887e513ce196c32e800b1b622adc66a88bd2241279e0648cff0dfe279c0f6899923ed33fe55b85f70be604ac275871d11fd279e1388e8507821c8c19884eb05921e5a06ac0c90fa2361464a8b2f0fde43fc0968b890fca11946d78cd3019204b45c491f70b7603544f34c958fa208f46c287ef01920f0c67f8c95156e33547068e438cb619748c78e39853a07b2706c5b31e4a17ca1e1c7d11b0a2cbc064423d9b0a1fbc40c87d101920f0c2e18bfb19c60d8c5978cf313e209c467e865b0cba002c101913b03aa36c43b185150a3208f26d8d0b7237533f62da8f67134a036a679d0ff025a2e24679865d19fa0022679c12d171216d459a89a513cf34ec55b8ed91ef90f0e6c287d10fde03241e18043165e) (ReplayFast.packedGroup 6 0xcc41b289be802b1f3c3e88aeb0ae6005431790bd15823f842bc8aa307aa0f741d68b11182e31d453e898d02562f5406a836304c6327c19942638fa20d8c3058f3d00e2139c26d84690899005604687cf0fa21f4c4b080150932125c4ea8f02802b098c46e8a2512da1874234826f0ec60a7414f898121763be400a48dd98ea266c51d857519b6325c4ea8edb11b9098e67f8a2512da1874234826f0ec60a7414f89811df2098a67fcc75133628ec2ba8271192e3aa44ea8edb2275258604687cf0fa21f4c11385750c463aa413489d5047a258463a8d4d148e29ac87949d59d5209a4311861f13aa13ac4b08d4d0e4d33f68348d1f0e49153e2a7838f072e0a5c73e4a5394fa294c7f04a45948a1cac88390bc948b291453249f3902217245088b3313e533662b4867b20160b7c7e6805699ab008c02b8f4d238201c450591f099572b043c88a38948b2bac5608a39148a1fc258aca0d1b2d2bb672a8aed080d289630f84e5231a395420382c10e51275e7778e8d2315272634b871292db101c32a812b1bde275c902461da16e441c2038ea90caa220a1d4cacb139228945568a8714de290c58a896d07560ea445c8b650c3a47e258acaad07ba2c52505c563090233d488d4a05953a29cc51785791231266e32a82f292e731d40368a6b00ca237685c886192f615265028a4680df23744b985491eba266c505806f017a029c1a0803905f607dc4304c67a1222acc560857915822b8c5328a7d05f620aa498c9310caa0f8a344c80d0dee1a244b8804298bb0ce47598396984b294c53e4bf18ca62fa632a91f0977f0bc41468297071d0a4e2b38d310d163aa4676829296c3448c7ad4b2f853a07aa593cea91afd2c66034806d05863b6c1cb838f049204945234b15959629bc4cb8a4295db0aec3e14ac78e7a39e2561cb3504d609846bf806485bf0b7c8c34aa790222ccc1b881b10b9a3ba4121c6fd048610d21f1c37103620f8a552c26914321c9a514c36316e62ebc19944a394fa0df42eb802d95c62b0451c8579212228a40168ab31372286c57382fb09452a862bc8a7694bf1cd42a88c9c945342b452f8a2914c2253c23a8bbe9503187c805896107ee0fd48f889d587aa2dd490049619d52479466d8a3a876f2cd47818071011a2bac48490f719b614543958399076e10a42e68a3913aa22bc532895b85f63d222bacb350be645544418a3b00162c9c76c829b0dfd00564ad80150aea2d844b04a6b89da3c0c7548ced2225294e1ee8aa2947701c42768f030c3e11a44c58981240e125a4f5c167082d275e883826919da0e52179c239025631d48cd8062847301a40358ac6844f04ac1ff89451d5208e206ad0bd17e22b9a064c06b13490236064808d01aa0d6432d865d0fa61f444eb85c3044e3adc85842278fa218d453591f12286170c07583f906660cc42d882090572010417987db044d275e3e887d3019203541ac865d0cb602344eb90b1101e0dbc75b82ef0dee171c4bc80431629275e3e887cf019203541ac865d0cb618d40468a6b23e22fa48a183f9135a0cc489082bf058e2b0a3cbc0a706311ad602980510ec506ce163872881ab023406480d50f2e06cc35a85c313d618d432d865d0fa61f4489a880f169e1bd40208a3b19b2002c13583f505ce0e3c80583b913ae340251dc65d0cb6004409680091eca2a4c2d88aa093d7032435a85c30f9e06cc3cb80d5011a27ac2d985b5169e033c3e8846b090e120c04c8f7d212242f403883f504d60e3c1cc83b7077207b485c81ef1a8e1fcc576898d12961b0457146b583661ad431a89e78fa2425235ac7cf0f2e035404680c923ee26643e987d103da1ad400789e707ee0fd410d81d5071a17ec6558f2501b6171c2d949e78d6a004c0d987d10f2e03543e78aeb0ae603248fb8c17024a4394319846b08ca13d428f8ae314fa279c52983b507660fbc1f68893937227bc50d8b248d6b1f3c06480d523ee26640d9808d0d6a0fdc1fa88ff04ea224c2028cf5091a131a449c12d11263be235ac1b30fa21e5c06a87cf15d6023435a880f019247dc4cc8c751382305c202812521ca18cc235848d001a0b9c92287e320ba0e6451d4a539d3e2b9251dcae313cf424471a8a7d131a252c35e8b6303ee294a35ac7cf0366390a2f5c51b0ebd101601a80310b7506ce3e780d5011a03240d985c30d6a2d3c2f5865b0cba2a042028a3b13e117ae2da8f6713ce1cbc2f58c17001e0fdc06d46b5819206cc2e187cf0f2e0234552865b0cba10143e987d123e20fd41378f6d12123b6c02a84e503da1c9c85c85190d6a4332552c5c30b6616d424384830bd609c483d87d30fa247c41fa8b2f1eda3e044ebc1ed184117ae4eb809521fe0fd47df41b38f9e1e5c06a808d01921f442f581b30cb61974540840500e228ee00583f51a15101632e865b21fe0fd400441b3819247dc4cc84050366004c1388b9711be07b423281d521ca086c4498a92836703240d984e50e7e131c88280348bd71f4404680c914761f3c2f541b3819206cc8fb47978fa6032404687cf06de03543e887970cb619745528c250b861bec6f2862f23e20fd41718aa7163209ac101854e963333640968945072e07ac58c4aa7807e3a541268023039e2a9a612c36f17d23adc17786f70b8e010c126824f175e2da415f8203154f3fdc1c74aa58192)))) (q (q (ReplayFast.packedGroup 6 0x4ac46f90e315860e3c52391a911ff41342d987e1092d237e2fb8125025617cc59a8f0309ca10147fe88dd948e46a21dbc3b70fa2005446e8625a30634bc3128ab691bb1f4400a83b70952460a37fc6ff10c32f74551471d80da01ac67a85f28dff29dc53d863b13b915d653282fb14f912a659a878d1e06325c03343b78fa200543e787d318ea269425486e3076e2adc69d8367071e438c24b826b1da90ede00a84a90dc6305c09287cf0fa6269463a83b721c6125c5618485006a0e3c5238f9689531f3c3e8854f156e12a48c1454f8f9e1f441db918286cf31d41798c8b001a002c01a8366895331d43e8801505e6322c251c00d06b1125e36886cb058e1e521e1c6e504161b421dbcc750fa200541798f0306b21b8c1b3803506d3325c3c7800a86cf411c5ce4359892a2e74168c78f23e10a4e3ca8e0084c71b3410881d3235e3fe2121c6d3173a074c8d7423d9582426c70d420f8da23b6c365402f8dca12545a3802e81ab14f429c86ca80df1b342a086d0805f125401986d0805b0d142544015811a15cc00a802f0ca20d6200ac7d10fa61f3c04680150ca216fc7d285b5047a00b440880d51ece3e448d38f7d07ea01ba06ac6510b6a08f47068f250c3e3aa48058aef071e0fcc1fa83c311fe06c42998692805b023400a86510b7e16d43e8802d01aa1bd41b440d5802a02342df8651005a3d9c2da823d1efa083c7d284830fa21f4c3e780d507aa39547f084db1dc2441c4c580511a9a1c7206ac6510b6a08f47be8c750dfe1014317826b071e153c1cc820301a908f60958183182d083e3e987cf05a233cc06c88bd231e25ec430838e805b005404686511f4a16fc2da87d10fa61f3c7068f250c3e188c75485fb15de04ac016820f19fa429a107c5fb0256294c8d986fe805b023400a86511f4a3c942fd812b0b7e38347548aef0c4617f423585b50fa21f3c6ee807b005a203467e86932122151c2b388ff044e0ff41c78399041e1fd44c6894b21222b8c85186b8841f2aec57990cf14ae290c01c88f6805b023400a86511f4a3c942fd812b0b7e3834754802d07aa2d044bf8fe0805b1f3c3288fa51e4a17ec09585bf1c1a3aa457787d10fa60e3c37f839901aa0d8c113848d23a500563e88573011a0054408820f005a18d43298655047a172453e91f119b227cc3f1905d0732402c30f8695036232aa11ec7d1141e1f443e98573047a47c46858262847b29f48f88aa7158228e43c88399071e09bc131402d802a023440887d10fa61f3c01685c91f22469c03783f707ea47c42b1868b0d2617f475481b1148901be8058c1718ea090c1c7812b024a18bc3ad8cd4805b005410787d10fa6023411e8079005a24c413188df1dc21d041218e7907ee01ba131d0a318cd090e26d8908805b0df43e88015041e1f4c3e7823d15d601e404685d714fa49040168a8104860fdc1db423d802a1f443e987cf011a1a2411e83d507ee3f84121ca810ae908f604680150f9e1f443e9868915d60dbc1078c1702560494553823d2016015c174922e847b136c251420f811a20441f9835f176e0cc411e820f0ca619548b5420f86be0fcc04688111282083c0d885cb234e402c218423d857e0ae41cb843503623aca107c35f07e6023440887d10fa6305c4a08cef166606c42e692270486042200ac23d011a083c31a80150fa22fc480191c6847b02341078635002a1f445f88a2713cd089e13188dc841f1f4411e90a7011a1f4400a8227047a1f4c2b98961041e0a4c1ea8d85092e17f41b344978ace01b440685f31f6a14f4817436790023e4c4c68c1521aa437a149c08d002a1f44113820f12c201b45df8293066608f41b38c16852720343f187e505250d9e0598eb306ca0cc40f7896c844f1bd41b3420f8f9e1f44046822723e20ff463a8c17002a203424b897312821aa475987e50d261a3c19c856d0bde083c234844d006525ce4b087d1047a023411391f107fa0d947138e83066202cc0f787d112db2acc8488ac11d262b8a4b0c08d044e005440687d10dee098c1e7836711ba159c4b0812d0d523acc3488b730c3e3aa4102846905d6481c3e149618bee17ec75482eb12a525064a08c1691bb3df4514423d802a1f3c04688df047a3b8413487411cf21c8c3b28b610c3b307417943cf901a1bdc4b8423d8fa20234513822723e1005604680150c6a08f489a426386c6334a11ec7d10caa1f3c32991f10fa6098c137823d144a187472a88dc847b0e3c1cb81250bda17c46a689d6802b1f4411e8a53047a2c3404687cf044e1f4411e862f002a305c63a896112e601b45058071079e14e42f98ea904ca25b21e7c5630b921f4488d83cf0bde3ed426149738fa2089c8f887cf0fa225cc754826112d925ce561896d871e0e6406a496186c6182c8128f3d141601c211ec7d10fa61f3c046823d09b61bfc4b6861d059223763b1829f13161c7638e8a928dff136c60b8c75024a3ff45358d4d148e1bfc03844db80aa187c4414499807e0dcc855423d811a1f3c3e8849907aa08f48aa84eb0c3e2dd44c54499811a1f3c11380150fa21f4c60b812519de126426d915509d6187c7548ffd1a9a444a26dd1f104de3db41c78edb12e512662e486fb06c6182c3f6833322aa1a1c4f48eb2802b1f4404680150c6a194c32a91f120aa44d4131c3fd1eda09bc76d8bc10672) (q (ReplayFast.packedGroup 6 0x1fb425d80428527004c46f84f10be617ec311812b11b902be06487cf0472005417986d70eb61b943e9835903d2468c20280af164e01548e083b921c604ac82b8292880b41347d240af815e0bca149c35923461b9436b87d303d21f3c3ad85fb0bee112c754829304c244641c940af815e00543e986e30dca01e411c80c90fb61f843f18ff1080a107c6778a7f0d51107e60b8a9302f2438a202c405083e305a26dd0bf0f4502be00a86e301921f3c3e988df015e0e6411c86d70dca1f6c3f087e31f6a3fc4754829106ce10141cb841f86622a540958b68880b12a41fe81791eb10bce11c80c90f9e005424b87d306b2413401a84bd0896121430f8ea9097e01a447f84050fa21d6c17988112382402c80a81e885e703243e78ea904c2188c179838e87532a1c55683dd07510bce00a86cd0eca1f4c1cc8a47083e0bcc19c833106ca3f5220fc2bd1632091c1b98042880b09843e982b9042a082c3e8875b03d20a848e083b787320d9e6d582f3a17a351c4008ff305a342fc66642398192005411c82d10dc61f3c1798ee10fb61f847f88179001646a414e8c8a85e70bcc1b442d1847209c406487cf002a3b8402882d107aa23fc09583b707290b461798367053a46a211cc015080a1b8c36b80c90f9e136c77080af04720b4459a91e5001233b464542d185a22654276898a84733b8402887d30f9e01a411c899b00c63efc0bc80b10fb61734349440581921f3c00a84db1dc2101447f8c7506ce00cc3a384ed001a1e3c4c5440581921f3c770805104d208e44cd806307aa47941dbcb7516510d6609683591669032600a80c90dba0edc37f800f0026301c202806b0f122f8c03788ad0d96081c10981d3203a01e420380e10fa6203c3e18421083e106c3f68395243e17424a0c6c90f7d237e0298d388dff005406486dd080a1e2406a86cb0bf6123c895440581921f3c1db80150dba1012362c5791581151627589a481930edc4a083f30f9e237c0648f750dfe1f444e087e10a8a14e42d991828a8b005437287d112e61b1c36285449383005406a85fb2306124c87249418f9e237c064806d00d60edc00a84070426250403786e50dae25ca4d2c78d169125ce3e985f30bf626641c68f2a928314f429c8c3e91bf032403683b7002a25041f988df0a7a03544b6c5391c01237e06480150f9e1bfc2f985fb13320494096805700ce237c22e848f08991bfe00a87d10dfd250600a83b701921f3c3e9806d00d6101c3e886ff11be04b459a89991a76393237fcd2f09d62adc2f94359a3ea31f2064c3b701920d641fb83f500150d663e780150dfe1b5c37280c91282004c00a87d306b246a40f68055133230ea4a0c0150dfe1b5c37280c90f9e00543e98359001646a471c8c8a8dff0edc3e78015080b23fc1fb83598fa62692064c3b7002a03241fb83f511fe0d6487140c9802a032436b8359076e12a4202812b025a438c5d783fd0da641346d586fe880b00543e983b701920d6425487cf0bf617dc28689991a7613c4726844b09460a4a1acc0150dc61b5c3e783b7080a04ac096838d06b23c0c55b8b1a880b005437186d70f9e0edc2fd85f70a1a13b455b8633216e05647df806306b310141ac40c98f9e0edc00a88ff0fa6032247fc20f175e2d0436644a985921e52251c2c50da50ede00a83b70dba12a45f184a289530edc3e78c75002a1b74254806b00da1e2403780d5115a1b2c247853300ce081c0e98ce9072e049447f880f201647ec3dd48ff8dba2efc63487d31a9918965708acb155a2f6454344a9802a1b74251c4a30c4a203c3e78c75002a1b742548033097a26644e0820f001a1214173878b12f1128e00a86dd094618966038c290015128e3e78c75002a1b742548033097a128c22584bf0bf61e2c09286cd0c660ae428d85130f7d00ce01980350da112f62f985f70256083c2258034895331d41b387831a3e26540928b7089471f3c4cc80150dba1b44365878b1db609d409587d31a760e4a1dbc015076e1f3c63a84a3095201ac24985b30b76171c06d835f06621f443f082131ee6481c36544a9802a0edc3e784a30fa6102c3e884a9217a18940dd8573182e042c09590e323520a8c135821103ae0e3c1cc83b903da3e6c1b78cc316a61b941718765049a010c57580e30b8e38d42da898d131e26444c980b3115e256449f809315ca23fc26685f30bfa2b5c4f78ae714fa15d45598d0f0aaa316418c866f0c7e12f247fc71115ae26e44f78a1b14fa422434e8d0f14262c22312c0150f9e128c63a87d111fe12a663a801512822adc2f98f030e32325c20244a3802a12a425187d10c4925863ed842e91bf00548d18f730e3b123c58544a38946237a2a7c36f04160b8c12344a3895200541db87cf18ea0bcc2a78ab706ce322c37184a28a9f1f3c36b83670e8a2422254c3b7002a2cd42a784a90e3a468c2f9806d0a7a035426e8539187e1b948058eeb0da51e4684e8acb150e290c3c88a6e91bf1f448c143b7802a1f441db88df0f9e31d455b8f7312da01ac2498d2f0b6616ec4b085c701b61f8461e496d802a0edc3e78c750fa23dcc46f8ab7128225843e989a51a763ddc87149619332468c826844d0a1a18cc8e58ecc928331d41798c8b12630034005840491bf2cd42f985f711be124c38e853d21ca30fc20248df966a17dc3e987cf024a) (ReplayFast.packedGroup 6 0x150c6979203042e1ca44d58b3f07e60d7c1c5896083d306dc47f820f0cc212442d590ff13e21f4437f800a806b00543e78653006a1b5c37f91f0806b194c47f820f06d2194c01a82f6808b1f3c00a80450dae1b9405780370fa607a43ed87e30422194c32d91828423438c8d48ab120b907a600a80450dae1d6c22490bd0dc602bc01b81e915d608448d1812d2306196c8718a9307321a9c71a421180221c740068211209a19820f4c015008a1b9436b87d303d21d6c37180af006e194432990e307ea470411c91a3092a47245e042399d5202bc00a80370ca6438c02286d70eb6112400882110d8e112c0578015006e194c87183f51022194402286d70dc61b9403c86351fa215cc3f183e315ce41741cc8c45236908461fa91c9089a17c42708b3c808b005401b81b711fe438c0648bc104ca083c05787d30472004c8d48211072e0e3c3e885ed0be2402c3ad8ab106de093425a802f008a194424e851c8473005401b81b711fe438c0648bc1041e0edc826838f002a03245e08037015e2ccc4df8635073215cc3e891092126475a057c037002a02bc36e87cf036e08e40098c070016195409581871a46466c3e98d3b11be30e211cc015006e02bc36e81b70f9e1f4c11c87831b160a4c83f812505e619542c643a994ee2a842cf42f391fe00d47fc4239802a00dc057823900d20ea211cc6dd0fa606dc3e788ff047200cc004826b81922f0211cc6dd036e23fc008800d076e1e2c0648265101a1f4458a87bc836f14fc2a186ca815f1f3c05780370c6a00543e981b70fa208e43f1826b0256061c7d8919b235509ae00a8037015e1f4c0db87d104721b9431a800b235209ac37f8ab1071e22f48d54239847201a4095818723361e54131423991fe002c8d4826b0dfe152411c41b7802a1f4c057803705e61b5c36281b70dfe47c4095849900c613b45fa8ab70e4211243618980836f1b1400a82f30dae00dc3ad84491fbe005437186e500f21f4c05780370cc2438c25185ab209a16c4096809b0fc606dc5498157020e02c2251c4a300291b1600a82f30dae02bc01b86c517d21bfe645878f04de1ca42f88c7115251b1601b8655002a0bcc057863521c61b1436391ab0fc60ff419846c585e6005436b875b0892128e05780372392128c5e08e77072d128e25484a2876f1984826820e85e70bcc0578037002a0edc3628661041e23fc87f904c8d8b0edc17980150fa600dc095858d830e126401984ed17ea12f669d8390893306140c38ab4883f1984815820e876f0bcc0578037002a125c1db8069139e032447f8bc120990ede00a80af006e438c1d4c12b030e0d9e56c839685e7005405780370caa083c47f82f705e600d63c7826f0e522f04276803485ef195450e800900650bce00a80af006e195447f865121c603245e082f3152a3ca488442f3806e18d48d54265857a0ae436640c9857e0b0c36640af8f9e005401b85430a7e1b2c3728d53235a01b403580af0a8a0ea2057c0150fa600dc29f85431aa61b2c29d865300da01ac3f080af1a5e262c55b85191b5a1c7486640af8cb6194c036806b0eb6112438e89c31b5a266469d82751df100de0648015015e00dc36e880d0f12159c06a87c30f760a641ac4037815e03241db8367002a0bdc06480af097a00dc3e8861f1d52402c13282f2876f032417b8015015e12f401b87d100de03540e785f31d5244547a642f7815e03241db82f706cf17cc2988fb485ef02bc0368015076e1b9417b80c90f9e00dc3e887d3097a3aa41328367083e07521b3c75b0426073c8e18366876f005406480af006e1f4425e806d00d61f3c03782070753084c20383b719d10e262498fa4806f005406480af097a01b43e7803707121b5c3ad84490e3a468c0968c750bf60fcc29e896c8713005406a85f30bf6187c0968067091e1134365853704521f442344229966620442e484c91422010201bc015015e032425e87cf006e1b5c3ad84490e3a468c00a86d70f9e445463a403781921f3c00a80af0fa612f428f806d00d6175c03780d503de17cc2fd85fd0c3e3aa4085812d00ce101421c848f089a1b2c22787650a6e0e241d482f7042e15cc3e88d47217a1d6c23481e90fe20a842e484c9131a264c1c68037202208a419943a98bfa0834070820d0cca15cc3e884690b92132424c858d21860ea21c4c6cb0eca113c08581ef0fa619941cc83890ae61f4423485c9099200dc2c68041042e351c1b287f5066626344c982298166024c4008aa312221b142ca83e1003222541ef89ef14362b9c52890bf10960d2411481d910451636106803f07521fd44c688af097f15d42c644bd89d61e3490183599d5217ca057c0c9002a02bc36e86ff06b2004c603800b025636ba1acc0c9002a02bc36e86ff06b200cc59384bd12e612fc22588dc92e71b74034826111fe0e3a46ec4bd002a02bc36e86cb041e1d940958c1d072112f600a80af0dba032437f8359097a00cc593880d052e33b43de87650f1600340958c1d182d1bfe3c18ee1052709a43a087228487004c007806907ee1e541214239839e074436684a9071d02be0578013019208e400a87d30fa236bc095800b235209ac14986e5083f07b414d82f3a22a0e3a149c0131b5e04ac005821104d646a43e887d30f9e125c47f8263057a0e3c149829b10222ccc0f6836f049a))) (q (ReplayFast.packedGroup 6 0x19637082ef048d018e031806700ca169a39fc64319011c6638c86ca8a131e0c39f87bf0a121c8264fd00b07ee10ca649c1b10b96198263ec20d0dc214b263cc37118eb171c3f64c718b8e03442db8d730b6931a63038ad298cf1e2c3c485a698cb1a44347856f0ba5315662a85ba98a734fc8478b068e932e24275865b0be6053c3c68d2f12fe47cc3a4922a989712244fa407d851a01f21abc3571ac504fe31c8d0f056a04fa2f4c305060e208c26a85e8967f172c01f8b3e988f15ec7c249d991ce261a0dcc03f1ade0344629817b037100ae42f8033041a2c045a08183066900a6014802b1e72276215ac7ff056a200a61dc6dd0dca030a5c7c36d171d30e62bd8643191d1fa632187e8985320443f64c1780da101a605c3d51ac5301e28f85a697f3239c6ed4bf1807238825f4c3f306712f765be804697830a341244ba394262e760398668967f15bc37c84c88b4f2cfc2d34b7385de1be46684b6f983a0ce25b4c91113bd1e4e17d879296c31bdc5b749cd8b922732505c3dd067a0bec50549cd8dea273259fc7d123e12cae3a38fca95df2bbc5704b298b7a2e8a593c15b0c61144628885170d212c2e4bc8b0b205d032e06780cb001600c203fcaa704ca1e2c03f4b1b8b6206141074b198b862c5624586e3144f16cc0db820f030a16da512cfeb0da123b64a68fa680672c04248820d0db601bc42f8fd90066100c7eb8f6e90b33b9c0358ca900f71a2c349815500f51dd62a084c888af134c3ba8710861f20442e48a1082872e0c5b2857b1cd61fc42c7828b0286141441d8827009e2164476895f162a115c055830f144a289c4934457800a115a58acb650af6163c282892508a21ce451280ab010e021449387091cc928965b2858f0a0a375c512881c961b190c6314a099412268c4ec8a2b14e6296449680a7048639a401a8a7896170be402a82f095e7111c6234aef955a2a1c7938ad495b30f541c78ac2956b125480e806d15692b0e4f1912c957739a45754ab794f20f7454f4ab58f1240ba4f3c9e715952a9e1328bf89513196470c4a819cd229fe7aa80f094d73d2c8a7899c94b725147b5839094af29ec31c8a7894a7075c18d4a4588de11cc5844a3b9ef62b542ff8ae0945335bc19a83330cb2195c5d74a278d3a1ce2512c2ff0e72283e34f892694170eb46b642638dca098a4f3ca7715163c1c54e49418896157606a84f0836737140d944b5a24e3f9a240c24d04960ba40f5429d976a2c041fd8b40851f121422d84c4818f00fc1b689e7139e0bbc8358e9516d206940638051053a0a3c14d81e5096a10dc8ff818301fe00847f484810d9212dc2c64481898a1ecc4fa40c7807e273c177836d20d63a541038481034a302c4f3805703d6031c912848508b613142ae8961086e060c0ab80fe8abb1ecc83240c786da02b4063448180a601542b581eb08be1d744a084c488b332d43ff400d88b20034240855c907f0db401f883f04990e8657d8af107422bda4ebc9f113ae16424f8c57b0af22af24f4c7d315d1279e10582e3049915762ae84c493bb3dec3fa49d79ef617fc56a49d580da01a4171824d175e10b24e7c7d32001031e06381a519d514de29b85430d25270e63c85a29383032c82686d2801316d40678008934f0eb416b8e5d082926961d683dd182a388c72989928f270d2c1ee8a830f25266e2c08e3a932b2a5c7a58a6c8b57196c2d584968e831d044d387bc92e7228c12d496d8e6a37524b0c1a523d524c667781029213112c24a47518ea21efa251cb83119e43b425143a58daa1b2a004c009126104be1d2812f1dbd216e0e98216907f3a540e7821c8d4320fc41d882310b602fc35048dd903a208c41d887104aa0e7c46bc115070922f6147827490bf0834831485b908e207405f8de88fc3081c03747db8022120c7f7471d83ca015a37fc02910bd1b5e37282f28d8b10bc21a900b078e0a7c0a983d08d87082c7ed438b8dce0e2a353c5fb0a72112c6d7466186da34da0c7c18f0a9913f628184fd0ccd129602084c484cf3c0c2f985f709ca047c68f826682e31a640b8446388d6129423145f185d2344a2f6c5471895128e2518a6e8b1b0bac127829d0f7d15262189157086915160948dae897f1cbc2dd44b585d210b411982a089472a6486d8aac89331c740064469834a324a224c20b20c5107e24284c2876f3fb42788daf00a63f4a1c5c20b0d9d0da622586ca85ef06dc06a85fa85e71e3c46b426b892a083a131c20d06c63d84662424394b6216c544423981aa112c10740af8dca08341b18fdb0da22d046624071897e299201bc2150d9d00d601b80710caa005401a86dd015e19745268187025601a47d982390f06466c7054239802a00d403880370256061c36e81b70c6a07a45f5826283d301a41b34071802a00dc01a86dd036e01c4005cc07001501c60578015006a1b744078037036e083c0f486610fa2124447f841f04d601c20f4c1b703d2002c17b41e98f160b9c5fc8d010cf6461a01ac7d1006e00d40578187025607a43e78635121225142728b3f18c9084628b846883d300dc01a81870256197403480af002a0d9c034806b0f2a004c1218b2b04c501161468274806b01143e78037002a00d40f486d70dfe08442a2800a8423005401b80af008a1f3c01a81e90dae1bfc8f887cf0dae1bfc37291ad0a76) (q (ReplayFast.packedGroup 6 0x29342f985f70d5a254c57a85a702fe2e3a016c0150dca1f3c3e9802f005a0dbc40782ef0d5a01bc057830f149a491c2fb85f319ae254c21a817f0b4d02be75b86890ba101be00a86ad04c60bbc407836f1d6e1b942df85c317c6491c02185a712f22d8432e86c921ca17da016c02f002a00b4094806f1bf6407c32e8c6680df00543e9802d04c600bc372806f05ca036c0378043015e08ec01782e5006a0bac13b812903a901be02181290fa600540168263005e1b94126824900de004c3f0800b0cba06d601a87e5076e16d2037c01503d62cbc02a81b50b7e19445d2806f080906d619d803515863e2c3e7922d21da309c5388b830fd62de2094c0150fa600b4131802f0dca081c10580da815f00543e9802d04c600bc37282e5015e092c10380db802a00d40948be3209a2c6c2df8a66815f00d400a8263158608c404ccb751fb500b63e980150dca00d43e78099008600b41b1820d09ee30246aa829503d500b65328ac315d63e2c551802d147229f41d680a718223c4c53588af158a080454540998fa600bc00a86e5006a299c2e4880d0ade1fb413180990eca32fa04cc6cd046a1f0a017c7d3002a00d43e7802f04c642f40578aeb1f16026465f80a71b520d2c53540af947e344c5168c85145d026652e8dd11f4501be1c48098805f00bc00787d3002a1b9401a836f015e01bc06d8239036a093c2a780430b4e19746fd41b586de003c3e980150dca3fdc0f5805101623ea447f81b5085901be1b786e510220c3c021826300de093a11cc02f002a1b9432d8493206a08ca057c2e3015e204401780150dca00d4131812906d108ce53e8015006a124c365876510020f9c5474129801e04a42d3902b036e08ca094c65d025102be171836f005e005437280350fda098c0578369001e16ac09485a7205608ce06a84c6825300440358544815f0dbc37287ed00220c3c2df80af036e3c1424b40af85d23aa418780110dca0a842fb80d5025209aa037cff700dd00be01a80af0f9e00bc57c8afd21e224ca017c035005e004c00a83c31fb6082c13c82bd01b6287405786e50d96111c24c82390f9e1d6c85e87d30466090c65f881103520a8458f843484871f4c3e790bd0eb60054372802f04720af406d8013015e0f0c7ed80350d9612141058a1d04f208cc0218dd10486093c16682a1158636a4588802d1cfe393a150c2e906b1090e6e88f8b0dca075c7fb82431b522044037424396220eb40168c72846700d43e7836f046608d41e68ac305423aa42fa810b13ce090c400905b1ba10f0e00a802f057a036c05780350dca1d9425483c3041609942428043049a0dbc65f44a9802a1b9411c8035143a1e540358f82815f005437280af176a01ac0348794857b004c372904d1cee0f0c368820d1cad036e00a803504c60da2017c0150dca00d403187e1040e2d1c3668795057a12a4034802f01b6122c06e840306d1036e00a86e50fc2081c3668795057a1f4c01a8043049a0dbc533402f802a018c10386e5005e16fc5a98ba50086036c1b1824c805f00543728063040e1b343b287e1006a00bc06e830f080632fa11cc4e104710da68a5909706d218ec6e589d115190da653b8ac51b122a2a11cc23906d2157273bc4910d9508e629e8795241a01a411c421b858a086a736c2fb134b0d244d24e639ef63c2a4ecc9d90bc5397660c8a38965b01ac0d486591fe12b6e6e78609165a218a568c737075e308a54cc607114129be60c8a2e947b28f456d4a69955a290c5438a6f15c2416454c4761823a0e5a1a2c3450ec2297251eca3d15a2277c5344e5b840e2d4a72bcd690f2a01ac60044d389a6401a4dfc333066226fc00782189ca718a41e44caf995e169a726c06b00d21e625d6cad7172a2b0204dc09b00c529c67c58a73175a29c2069c14f072100c60698030855f0abc5674e43858e0ae43de4e3b8b861b8c2458dfb1c73150c58d4e358362204c21b4e27970624943fa85e30732042c1c94d7f8a3633b46bf4e21885a461480b83309c3b0b9c83646bd8d36249c0e286bc944b289436548d3870e234c2f3418f8cd2063c333480b90161fea70cc29505e13836257908291a724844694e0b8a7e06142d34e0186c2413a6aac0131aa937be3c287870b4d37a67ee8bf49bbb003c61e8ed30a821e526eace1d0fe1305e0358c169b6b18e44034db18e4614f43934d358f1a34d26d6c7230e52143c2774da5830e169a6d0c3ad1d41365e1ad8bb69b1f0ff47314abf872a0e3c0bf840694c72a7452e8a73144628ba50fca63157e287c51b4d7f87223e040a780569ae7402c1c84a4985f6292259acf03166a018a5fbcbf71b41296e6778a5a9adb3c2477b409f8af639a42c78f1b014a027c7364ac784e20e5233bcdb50e7a2b1c14987210e46169c83f8677166a3c740ac8fbe99cb180470e8ce49783204c8f6441d883a40a20efc1df178244ea6a9c4911a7316cc32b8b1b8b6e2c6c2d94d3782ee1a32689c7691479342e81887211916137c2d34d018db233fe0db820e8e33143c7f1871899fb18e46404cf595ae18e45674c319cd2181c6184cf38af62b3a675c3f7071d33663c6878f0b4d33567f282c119a30fdc2d3406f99a2335421782e304621b34037879499ab05e420488fe99a310dc21882311dba1b32655c5bb0b6a122c2ea4ca5830e3292033c76915f5) (ReplayFast.packedGroup 6 0x245c5db886b1c5109de01c89a8813329f404380e315ca1cc43998a1b137227bc3e98a650aea02642e685c70b9e2b5c8448ac1156618ec13b857921122b5c4db8a1b137227bc3cd8d13159e050c48d89391c36199c12689ac84ef15e419e8c151402263445d8bd51a7a21d41ed869f0d4102664db87d314ca29f436e8a1b137227bc3f6880d101e42245518e6d04ee309452881ef0131021e50d89b913de26dc8488087175a29f462d8eb7154600546798a911f812eb6043801517592ef61d69004975b428c3ff86351ade0aba13bcaa314fa286c4dc89ef184a09e211cc3cf0471021e571909115ca1cc43998a1b13de17342e385cf15ae42245608015156618ec2bc8475159e2ef45d68bd31236247c0438b65124a253474885e104ee1c140e286c09aab1c142f04c5b95c629f4574801519e6424452890a318b625243e98575124d344e3e98035005e2fde02384428f53204c6338e9b18e916be1568800836b06d44db88130e561f4c5998a65147216bc559830f1f223aec2b782010f8a197c2118d228b5f26dc3e98a65014e2b043f7849f0d12048452880390402197c01a8acf055e181c5fb8835016629f41af8bb6840329443f78121158215e457287310e66286c4dc89ef07460bf41298915115622bc30d8b2316b234fc10041b5936e204c3f7872b196e344c249849118ea06a46a580cf030616bc51c86930d1e15b457487d30fda299419d81b5014e2b3c3188b270f52034c32f4d4b95122ba2689c72b136e32dc7d28ae899ff319c73b80d6996f204c32b865918eb319c2d382e70f79283e248849301b2002c06b4305860a283a604c361181131ce2db85b3019e33fa638c6ad0b4d032e2488493019530a663387be981303445c0412182422ba25ddc5cb1dad2e763268f20824304845ce4bad93e221dc4408bbc973b29445d68b9d217a1cac532833f14fa2ba44078bbb0dba0b6c63387bb1f421b2c29985a697772e745d690bd14a22994574880f067e29f45a78ab300f22eec00a8acf13e22b945608ae317cb11d43f44bbd9a9647ba5ddc9a11b8231c25d9c3f907f6169a5d6ca5115460d248024b9d947229441a6857315d12e6640983c7086210bc0d78b7585da015a5afcb5f02fa003a5afd16302fa04c25aac2eb1f891df65de877d1cbd2ca67b08330964b059c0cf4b1f8efa2d7a58bc7830e8314b43a08dc4961f1b841778ee30f7e204c5014afd8c923cba57cc1b110262e3a57ac3ad1cd52bce5d9848b1c722c3a4edc48b13b52b6e1fc8a94958b15bc4098aa718ce22b255ec20d19860d6c7b04a8d814e398a545c35f18512a0e6248b651272310a53fc18301b929c60e781e694d7122c8984a67814e3cb2530c90d0b2114be0d8835d08690aa629782a9108d29761ad842e94b319640678b288063084c0184a4d87c232da51fc77107be200232fc443152d08e61b282390b8e03446b180150b6e35bc29f81870cbd28de06b85ba9463059c3344a2f8c823bea516c6db053a330a0a1cb65028639a20dcc3610b8a06e2514c30101420c5a50ec16d02e64382504cf4313cf391486849db8b7a34e24e8c9db0bb21fc24d6c4a10b1d26a653f859084ef006413b49a79b3a2e62172c23905c909e619e827892e3029456d47e98d2e1fa24a9c349134d24c60098af2917f0bec4d448318696368222bc69708ad07a609381e8825b1e0c4fc4121861215ca031c12100c5046e08d8062824f049c03140d781ae018a056c0ad00c50206096806280430204031401180220082098c0110261003e007813081bb003c06e40e1801e03823f5cf091cd51d6e0f08245048e1bcc021474983161a32361c563090e130a353ca0914ed174655e8a331ada029c53045ab869622820a9c15302922b1a254ca31146e12a46bc454f93e22b54543910b14862b2c45f80bd0c8620c22a2c607106914862bd8a9e89c309bc16544c78c8629dc1ee8a9c895328dc31c8a348947184460c449985e60d12240cc87188614847c3441f8fa22bea202c9ad1e7a018a1e1cea91bd1048e0918062876f16d42dd85bd08c90da622d841e86b306c42e5868c868b169c3c688ac862716f45f242998a3610c421781550532015a17bd04520c90b96068836500f22d543e990aa857b034451442a1821e2c9213cca831d9d09de2f185e1026e10f458b426b818615ca126c63b121a2d944888b59127232ec65c82b51739090e5dd8312847b0e640a5423b9af6249a11cc3650b8e35bc581823b135a08e211dc5c71606124c6b7818701d508e682685b1080508d60c388fe84631f4400a8233005e1d2436b85a683d7355424040af965e07ac02a8c26812f0d145158a59069629ca017c0150dca08c43618bb5006a0054372802d06e600bc11c85a7012e02bc3e982310f9e2f8c36582f708d6042c11a40978dca0dcc2e689710ca6035417b85f31fda025c3438102847300b41b980150dca01ac11c85cd079e069c32a87d3092e1a9c0be8930847300b4119802f006a2b0c5d642359586128c48d823c84631d9411842338b8e033c7554231802a098c0178129806a32fa06dc6511aa62e941c483b6815f1f3c40c8c75230500be01680150dca00d401785c71d6e098c8a586350b6616d41198491076d01be71d8bb2805f1f3c016802f002a1b945999182805f00543728b3306e600d440782ef248e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dd43cc41b595d206d4551802d002a1b3c56742e5836a2a8c574802d002a2b3c4db86c7101a0b92363c1b515462ba40168015159e038c0438ab3136e1cac36386cf951a3f02363c6f50ade17243e287ed048221620a1c6070285168632c8d98810f021c574409987c227aa043c5a1159e026404387d30af629f453281b515460eb451c802d212200c211ccef30fe9026604c82388d43014c2b68517123902662d08acf01322b040da8aa30b8e16fc51c82e5951a15ca11cc0991582127c4db86a104720b92350c7d314ca168456781b515463c3451c45a1805a005225cc0a70c0e190c5e94099813211d42cc802d15ca00544f887e9159d021e0168086892b021c51c41b5836a427c04c41b595d200b400a8acf0c7206d456b413f90260bbc09f438b8e66337c74f882116c504fe2b78fc481b7183468a4099805a2b8a018c2fb1716256a016c02d15462ba4018813e805b00c453e8bdf15d226dc016880d15ae203c551803114fa344c7938ace805b00c453e89b715d21b7439587bd0f760b342a3802d0886036c1c587d314ca1b340f780990fda0dc45518c25075a25da04ccae900621f9404c438b95d23f0451c8ad715d21b1c7a88b691275036e574802d088626dc36e872b0f7a0b343e9803514ca2b3c30380db1472029c7348911131a30540da8aa281b72ba44db87d314ca00c453e86dd16662a8c61286cd075a0e2a016c9b715d21b7439587bd059a00c453e83e7005a2b5c3e98a650746036c51c8b3315461b341c5c1ef12ed036e57489b70fa629941d1837d0dba00c453e899706822b046c985bf01b62b3a016cae9005a3f02100c1a910261ed42b68c9e8243319c365849318e100c6574803106be2b6c01884b9136e1cac36e880f0f761b2c29986a10b4d00c657487ef0716048455185a1158212e401889b70e561f4c36e8a650d9e3e842d384950cbe0f6402382fd101a1ef416685791c9e080447188750e062b9224ac6cf136e1b7425c8031093e16841c584951f42169c009872b07fe1b747d08bbf06ce1ef40be8bc6892b1b7424a86ca8d9f26dc36e84b90d9626dc3e98a650dba0e2c55185a1158200c424f846b091e2ad44068ad72116011c5c084430d8f00d4567438b89720e2a2d0c6cf0b4226dc3638dbb067227a450746c78b421b3c06c83390d8e08341998069092612e4018849f136e2ba41af8a890fbe2c2a367c9b713d2168481987ef092627d42d383ff097200c424f89b7143608345478ad716161b3c40b4a8f81b2352a50dc4b90d9927d625c82150d9a26dc4f4c6dd15d11b3e3e9865f005a299231bc6570cb2169a15dcc3f1cee035c15d45a1936e12e47998ae8897326dc63384b9158203642d08ad70cb216ec4db8c6709722b0406c89f48b4326dc63384b9158203643b28cdd159e18dc5bd44b989721d9450d44b9936e2ba43e98a650b32319c3b2803104c6080624f8079040203342e68365034e041a100ca3904022a3c01a82af0ffd0aee367821518a900c64db8ab3006200de3c48c4a80632acc25c8ac1057626dc36f8031090a1b2c3b28ae9143627345d68040806326dc55986df0b4200c463380370b4d00c615d8031008227a45328b6f15d226dc4e6865f005a2b5a5b7c9b70dbe30f41ff81e8806300c45b7833306ca2ba25b7c4b915820f5463a8b9515ad168655989b70b42316c5b74c75936e316e5748bad901a0d946f34b6f806226dc36f8ad715d21f4c1b28a65066600b447f83ff088516862358ab31472168457484b915822b5c3e98b6f14c92e062c0860119f6167a5b7c02d088600d42bc84a3159e24345e88d068b430aec02089b70e5615bc2d08ae9137a172440685a713ee05ec83884668b4326dc15d80410b422ba24fac7650c6f1b245b745a18ade17244068636806312e415d89b70dbe1cac4fa846b091212140188aa3170201047598ae90fa629942d089bd0b9215bc4068e0b0c6f27dc2b8868a8b4302cc5608ad723c236bc56786370b02180467d85a09703033400590ea806327d42428489136e1b7c3958ae91766203c1af8c7500620cc24fac4b9057626dc36f89f5019a01043658765158226dc50d89cd15d1286e84587fe93eb26dc63389f4897326dc36f848b187a12e406c8cfe8973122c2db85c315d10aee4db872b05760d8c574438b9d5a26da15dc20d1ff61b7c6628b810306169c63382bb0b060e2c25c87be9403056431949ef8cba196c2d349c78f7a34c43cc402da0de2804560802d1546271c0178ace805b280456089b70dee1cac177880f18f21f142a3802d0c222b3c31c8e36938f27bc4e3834b14712806332908b136e1bdc39587ff19e21d94551880f1dc5271e4e389ef936e08e467e8a7c938f364c51c46a180d226dc36e87d314ca04fc1af83fb157a0b6c199833114720364759821304020d9c32f413f827e28e41b88098827f06d456b8a7d0d422acc3e98575138e42245328ae50e6626e44f780a70682306448b8b65116a24e418a83a30cbe00d409f8ace938f344c67946a1836a42244db87d314ca2b5c5a78b191472271c56041b5936e1cac35086dd036a1ea2350d091010e28e400a8acf19e61f4c53280a70d4215d442a890d1cd11a863f78015159e181c679808714722b8c8488665136e0d7c75d8ab3214630e45fe87d31d6e29940908a51014e364c01c85910cbe) (ReplayFast.packedGroup 6 0x31645594827905a2b342bd8add068226d45708a3b1cd2052c6b6890d122e0ed439a8855116a009c52446f785de0db4772458b80c6015a2a4c331151a0ce21acc1b106b6172c3798c93007e349c89380cd0996015c0ab815913aa169c2b18ca906b10cbe376875483cf484c0f342a190922d7a11dc73d132d073e06c90308277361c16c40af8caa194c2d3409186de203c17786f716c21f4c12781cf015d016e2de8a6a80b32e0c27b80591e860e8c3fa850701220a2400d805b105a233c17e89fb15560f648688947037e04ec421883b12ba08ec144870b0e710a062e091cc80b313dc02d89fb00b2024400d882d119e2e0c1d18f430fea0a242838281054243440df8ed10e16024400d8b831e860e8c3fa8507051220b441d82fd04750a86048801b17063d0c1d187f50a0e0a2441680590502209c46484f701c6102c5d482fd07ce007c0138351062a162c493428189ee016c57d88cf17520e8c3f782fd06120df409986170276342456f83830676204c0d883d50a91016602d84f715f62e0c27b80591c662b7a073c35b1399016627b8a4101ce13dc52082a100b21fbc184837d14aa0a045428341065d0a06409835b05010cbe27b8a4117520e8c60942a189ee29040738a550dda2ba2073cba90fcd016602c84f713f6147c048801b00b620b45c183a31e861fd4283828901ce2b4c3068d4f05423b42073c72b140a039c697802c80b3159c409809103ae13dc5d48b8307461fbc17e830906fa2904053825313d20c5452a8a8506760bbc12782470f8a010c106872b15b61fdc1978c6906260162438c0ff0206172c03c43858362045471a428185de2ecc21a8adb035204fc2d380430b0504562b38d310f8634cc6768eae81232ea417e83a30632006402d882d119e2e0c7a187f50a0e05140488281104e3b4443989270e160e041c2816b010a39ac08a428197520bf41d1831917061fd40a28f43194213dc46782811c2e0e140b580850c0e1e5c08a8871118e0f9c1ec888891af204c2974889803e0d42048cba905fa0e8c18c8b830b161fd202dcb5717061e6c50383a31a061fd4467805b0002024409d8fad15ca06fc730889e8123006c5c18f4307461fd42838a071a0620b446782fd104e210c01388731112228c49381dd15ca02440df915280b72e0c1d187f51e86141c503882d119e2ea417e831900320514413884310e6228c2c580a1124e016c1f483eb1b02235a02dd0d1128e016c6c04ae587460bf41c18fad055a01d256dc42f1f8e1b12562c607159d2ade4fd89c516112a7e3dd87bd0d9a1b2c2b3856f04ca3cdc10b49e18dda3b8a150c4f7138a27ec41688cf21a2251c12b810d0541009e144902d004d1ed60db823480b7016c08a44f7970613dc7198de28e831e0c3a0872289ef1ed44f0801517522a7c3e8830909ee1b7437290fc89ef20443e883a305fa2ccc3f68a390b9227a43cb8253008629f40eb84f714a12a7e1d182fd06760dc418a80a71b7d1ed63da8dde93c32d5c70947b59706305446783d9128e04ec588850721a20bf470b882d17520e8c4f08019010a210c41d88a310da1ed42c5811500b6360449349e1862a0c641a4801b037e210c4f04a218dc23b8a416c82d14412a761738813036238d421a8ced20712a3e02a80510c612a361b08eb2946b479c5d24a1ba4261ac2507c0b1002243ac1994a058daa039a4f0c88903b92736106824692632a548b9833287171cc41c5455b8b9e156a402c79d0ffd07b654e81ed1409131e3ff8801098e2ada265c56908be132a2adcc49089e199c2ad8e1a8d43110c2b8c3a30295146e0678a88898306a464f44678dc6172407b856f169e1f441148041158a1214265857122510dae5998371036210d42188fc7052e015c0ad81570d2a176c260807883db190c54f41b3871e03f61ff83fd0b4d03e606184428177172426584c9088e02ea07bc6f5101a15bc07c80f700aa14644f040f781f21a842e486f5101a1fb42b780f70dd21a2c07e81a7035a32a44e685a7088e26f43ae846681ef03e42e486f5101a1fb435083650ade1f3c3e885711262111c00a89cd164e03dc07e85b70d2620140368537205d03e635085c90dea20343f6856f0f9e3e344fb80fd0d2a1a4c29f87d10a3603e4553902f0b4e1e0c32a863100a228344f040f98dea20342b785c90fda1a844fb80fd0d2a146c3e88f8d0d2614fc07b80f906ca0dac3e780151fc62c9c3188051029e27840f68a0d100a120c32c809b0b4e2bb48cd81b304d9201631a866300d2348c81787651009146e02a851b13c11a862b7880d0dea172402089cd0996111c35080bb8fa2119a05bc0bb016e2c224face1b222e246a4f7ceb512191e763e88daa81cb18ec62186690f3a03944c688b693d711ac68349e98746256a4f3c98d122233cc2c842678dca1b5c3c18be313de099c2d349b78fa242224cbc7830e4525de0369196923b0f7c6c642d395fa211c6fb82d2883f107c573485997c217142458e250db2033c2d98543208d01fe03f8b0a8fd30e641d1838f08851f9616491028f6b181c44b47758736265a04fc607013d1b3e0538a34892b03444d08be100f10b964f38c7a836b2634687883c810f18042c08ce50e1a3e12016c02d15d212540718087156626dc57486f5005a1cac17285c3036a20342b789bd0fda1f143dd82410d8f)) (q (ReplayFast.packedGroup 6 0x116606f882d18190f0e4168b3887530f3c5a780f686ff11d45e9436f905a037c5328a7d0aea26e45518a51134a2baa1a2c5cb09490c8e19a8a7f06610bd68a68a96856f1be426142878dce1262133c6350cb2195c89a88030b4e09bc58e4231836217141188ed6849706940678102846f0fd41c9407d856e01f211ac7cb0c762e5419185a28467037c15a8cbb174502261c0838702720222118c56f07ca2a7431b41df9aee0c84728418f83622eea015c35b005505de373848b0b8a31ca08dc36117cd037e70a89fa815f09c41348127023a138c02b409780d201ac0d98abe8123375c05f89ee80531b5c37287d10f9e15cc3e98263012e00a4057830f068a01ac0c7811b0fba02443b286cb0d9a11ac2428207046208cc05880df13e232d451d823500aa077c39587190e5233540bb8dc4846b3f8c4c540df806a44dc04d80df1fda17dc27286328467025c05786e50dae0d1408d87dd0fa21f3c1318029031e02443b286cb090a1b34103823100a601443b181de846306947db866081230c3c048830f08b1046e04b80af061e098c01486e50462046c36542318dca025c1b787ed015e2fec1878263005212ec118811b8eca046a118c0af090a11ac0148097061e1f3c0c786e50dae0d14035826306de1f4c2b987d10d9a081c463824f05d2077c395922b0ec6143c3948bf519aa37144f88cb5147605de093839107321e440bb85d1190e287a0efc6e50d9a081c057848508d600a404b830f0f9e1b5c1a2806b04c61f4c2b987210e46133466a8dc5006a049c4f88cb514760e441cc87910fea05dc4c68987143e244447389d70bc21b3a0c7c0af012e0dbc37287831bca203c6c582ef096e1f0a057c0970fa61f4437280af0f06203c6c582ef0d1225e429987c2815f1b9404b836f031e2044599804304c600a43e787d30ae61f4436b8233046202bc0ef4231846243c42a74233812e00a437287d1031e2ccc13187cf0ae600d4575823195822b3c30381eb94fa20d451c41df83d6081c91081df0f1a169c0d483c305d210dc7fb824e83bf1b2c90089091315063e01487d121361b94131802902361d94365846b0fa2063c48d8e1b1581063e3e7826300521b9408d87650d9611ac40185730fa2063c22184f721e1063e01a89f11476391c2cf8ac082371164048c03508862c4c8ae87fe8053025c1b787cf0fa21b5c37280291666171c63982310926169c06781a50b6a041c0818635046a1ffc04e8a3b0eca1b3411b84690732351c4f387f480531b94037809704c61f4c3e787d10dae010c08d84910926169c0488029006a19740c781df04661d943668207226e17ec2fb809b09ca2802119c7d12289077e3e887d3012e1b9403780430122046c24986d70b4e098c014865d0f9e15cc01a8ca7088612441b7872f1f8617dc10385fd1fb6092c3b281d703be06545898a2a832b31ec1d1898d115e1e5a0c7c1a9031d02463448090805300a40d48659031f16fc4088ff080531f3c2b987d1043e391c1338771147608cc486891716ca1d2c45a89390952029c67a8a7d05f60d044ad8a49104e2db40148287032a063a133c7d119ea1ffa119ca3b19e6397208dc6e500de025c3e782630ae61f4436b8b471b161b4436581ef0eca1e342d38b1b194a16fc24e811b1c8e08cc17a826717890bd669190e5072108ce22182330746077a119c23301662f12133c399147618b483d900b19e61c6c38f851d089e163c48b8b65122222d449c898d09521fd44ad8a86846728ec2218233131a264445d893f1f7229d453d8a5718b108ce4ee81dfa1e2200208dcb7b0cba1cbc5b88fc2812f1f3c13187d30ae61f4436b86e5012e362c365878d0b4e046c0378b1b0b7e171c1bf81df0cba3dcc4c0411b8dca025c365876504c604a204bc7cf04c61f4c2b987d10dca08cc08d809682ef29dc51584b914f1025e04b81290eca1b340f78177006a25744c6891111762f540f68f410d4e2a1a0bbc4431586329c0bb8aad150e290c3ba8aca82ef20b427b88b9196600a453989a3130a28aa08dc2330dae1b94248849300de169c021811b03be19642df8a891f8605dc1038ff10fbe409a0efc2630f9e1f4c372806f0086025c2b987d10dae0dfc01a8267194e29a48ba820703be26dc12182f5142d0dfe51d8aef185e26444f3893f014e12a2133cfc3012e00d489b8ca714d245d404d89b7013a052a08dc6d70b4e098c3e786e50f0614b41038fc31512046c01a865d04ce44dc200908106fe18ca08dc7cf1f862a243c1806f0fa6025c2b98a3b15de0ea42da87dd0a42046c4fc8d1f1f7514864bc82cd013602c4029815105f206243dd83d50e5642144c68993122220cc727852114dd0ea63e985730f9e3e7c0c0809b013a296c65386a0846711ac13186d70dca0dcc46786cd03de081c46483cf075239dc81585c70466033c2da818102f6026c08380ad046e27e42848fe287531f3c3e88625154615cc4cb88b912363d048ae83a8932f15cc5c184f7182a110c01a8f7a919315cc3e888c9132e263445d8a7d1e822a8a4cbc7cf0fa615cc3e8895d006a110c5618d4709ee22e45518ecf14f925762638ad5155a2a1c5ad8aca9193232481548cf8eca1e0c3c685a7119204a2263cac5185d04a609484c691931f3c2e380cf0fda2a2440c48c780462cbc391459f8b3e2f5456b893b1113) (q (ReplayFast.packedGroup 6 0x38cc22180351c2618e43e8861113461c043fa83b30732345c3f887d3185e25b41af8bb707e640fc15087e9021633bc5af87dd039605244948925085a244449c807d13be021c6938a3880471f44011406f810a04dc089402380460234709806f14fa378c31c857b0c221ffc3b28091121a2444473898d0bc21fc478789a28123378c31c87ff012248c457140919bc6184431c87ff21461c0468782b50af61e6c5598ae31e363d142c7859f08a2240c49584d90bc23394490873913220a2c3fa406f9bc6023470986390af601bc01186110d661f4c048879b01c226344c388e70bc229f46878c8119ba200c15a87c30a521c342a78875179217a2070c80f0dba1fc44d1872b00521e0c29687bb1c86280c10b81d30e4902463e986390ffe0ad40488ae70c221fd43f8828b0ede25b453e8a651a1e345c44940918c7218444c8893f11122b9a037cde300de384c046c035088600543e98a691a25021e55989b918b223ba037c6392379008e3e88de3004601bc00a8e130af618440438a7d14a228e41a387d3008e15d45328443014e30640a5890d07322fe2043c087002a1fbc5a787d312f1021e00a8e130c721f447238c6315c501be371806f0dc6008c0468087100a1f4c5fb80351856122424287ff15361d943668dad04de085a043c08d0fa2024437180231bc618443e98b4f008e110c01a8e1313e203846c5802d134617444c6891117aa482451e87ff046a021a070c46b09121214070872b005a322c2968783042e074c6d640e1990e1742048c7d10046378c3f786110fa60dba011cde30fde184437d87d10ae60c242ad80351c2615ec10e80230122298c2e78373007e2fec01488190d5a268c50f89870b4e239c0ba91ff1bb625141b38a5b01c20f4a048c0231bc6156c01a8e130c7209cc0148804804708746f1855b006a384c31c85730fa21844011840b14fa2b0441a809115c509ce6f1855b006a384c31c86fb0c220bbc4078beb1c91008e10e8de30ab600d470986390ae60c243e886fb14c60dcc01f91c7153609cc7fb8b2f0046257210ec9d30b86378c2ad80351c2618e43e886fb093e1ffc401876507aa29dc54d8a791eda391c10e876b1b6d29e631c85c31d6e46f253bd1351d6e471a4e9c5c30df62bca2adcde30886156c4e986391c262c6400a49d38b8629dc75b89d294ef2c648a1455b9bc615cc719898d122213dc49c891b06121bec308808d19022a84904855b14ed298e1848de30c22023453185571d0a2f64519489f8b8e227a233c30f08cd29d6093839094e72bf415a859e94df098c00a4a6b94d60672017c029005d15665d585210ab129ae25d887e90b700ec027890a80b7016c00a4767857e216a267c4cf0861068657f8af715f62bc434b87671689023604681a1196929a60148046811b32d401a87d3011a00a45fb4a5799921fd2522c89d0b3d27463968957131a2742521c0a1015216fa0d0c7d11a25038601f8d27020a06840704a3b8202052404d4a2b843a478c3c38722943f12242b284c882eb05d40be8106942f0d846934a0b9c262b4a260d0b30ace15b426085a685430d7c5db83f3054240fa502c81103623da2500c76f0b3d27be22589ee93f712dc03b45a992f616a20edc1db095127be246918883fb153c44681fc90170f2440549e79c3a169a269c25704aa134a4f2c8f30a9d240648084a893bb05ac2f149d7865a026a4e6c0b3193126de5f18c671f42169a4dac76b21ba1ffa4d3c5b309263fc2033c79d00cd26962d383ff06cd268e01687f080cf019c57b499b8e661cc4254423394aa48445424171927608ca048c0910b02378417d8171133609345c3869b0b8e32e415a854e93371604728892710ea0fbc48d8939133608ca353c6a710e5265e21a807d072d0cf619e881b11761ada2dfc5bf095126164a48b831e3e2bf44c0c521095125e6562836e92bb3b6455f492da01610ba416c82d156d009e416802691df20b47684143905a350206fc0df105a050a05bc0df105a02da1c5c82d0715237606f882d1c950b4e06f882d05a506d606f882d0369134e41680df09a50aa641680df0551233e06f882d179d09e606f882d04f1232606f882d1cd9093606f824c8bd320b406f85e8918f20b406f8c5290a320b406f8e049097037c4168a44813f037c416809e908f037c4168a0a9087037c4168bf08f2720b406f8792908320b406f88dc907b037c4168dc6825f20b409746ff905a1bfa41dc0df105a4292414c0df11dd209e4168b20904b037c4168984904720b406f8a908d6f037c41686b69043037c416892c903f20b406f88508a57037c416852a903b037c4168b50903720b406f8e228fbf037c4168df68173037c41680b88f9f20b47ff47c381be20b4607407781be01da302c0df105a18123cbc82d13c91e4641688208eeb037c6e4460f905a183a3b1c82d01be381a38dc82d01be269a38cc0df105a34fa36bc82d01be353a039c0df00e5114e06f882d08a5153606f854c8d9f037c4168d42800f037c00346a781be2092316c0df103d189641680df1ab5171e06f88228b7f037c40e459f81be20b4583454f81be20b44254521905a037c42344e381be20b441444bb81be20b4420406181be20b403044b9905a210a027c82d009d12de4168b22895320b441d44a5905a35aa24ec0df1035126641680df1079) (ReplayFast.packedGroup 6 0x2ac72387d1017603e43958723005903e601187ef00b61f442b980710052391c017808d015602ec01a80f71eda03e207bc7d10052391c3ce82d081771d943c7802d05a100d63f7802300b601c4014802f011a02ac04387d11c8e01e42e691ff182e395483c8401080e410401a82c1098e36b44c7802d0f3a2d9c26d40ab80f2173440881b1165a176c4d3810719de195c2d885a7239202ac3f28baf0da502ae40885cd072e0daa046c08700e2016c0148079004617342b987d101f208741f1881103620dc48ff8175132d021e017807100b600a403c80230b9a1f441b282bd1d1e087462783f3140a176c10983bb141d00be0388e470052038c2b987d100b6008c00a86fd14a2384c59986071546254c1ee898315c60f5453e8b0d1ac62b02014c07100460f3c72387d1005e384c1b9821f0b9a15cc02d8ab3010e0234571802904c61b943ce8a7d16662182046cef7131e2d9c4c6894b117624444dc86070af648c423e8b0d10021ffc3d087a3158205cc4d68d87057a1ae435f85210aea29f434c88a50d6e0f0c18f813b01420ecc4ce408780e2008c1e78e470fa200bc70983730b9a016c395802d00522b8c9188b0d0ffe2b0431a82bd0b6616d48a28f2513de0f048f340718ae61f4402d80230cca01c40178e130af6181c5598a39014e35b42c8872b005a2434488802917a226345718c7b0fea3a9c221839921862b045fe8ed910221a2459682670b4e16cc2a085391ec501c62b987d1147229440538071122222bc7348e13006a1f9c22140718fa229442b98a39069a029c02d8ab300721fbc0118665131a166c043840b102201c42ba8a7d011a384c6798ac51ada2aec73589a9106a268c350872b122e2d941cc816715822ff476c886b033e2de4076887907da02cc2908a89180d02363e88a510ae628e41a680a7002a00d42218c3b1e96030c39587410059021e2b9898d0b36238c46887d113722a8c57a8c151622384c30c802d006a1c042218f4705fa355c70b88ee80e315cc05387d106be01c45628015006a110c27b8f4b10c61cac01680ed1a5e02cc5d9833280e315cc63d87f508860e6401a82a080b71f4401185c9010e110c04683a9101a1bd43f6857309ee0e8c48d80ab01ee0d8c4f1805b005e384c0f68e5101c228ca017c02f0029016e011808d0156016c0388e1281571bd42b783a9061e3e4409b80410cae196405d8da2811b021c2218023011a0c3c135408d810e110c2b980c3010e110c2b982fd004602ac02d8e130b921f4c8ba8e6b131a22bc5c18aa3182228e40468373057a29f2055c573010e02ac22180f9045200541578aa881c30bf4410834b003a164c4d740ab8046021c1878e8e810f008c01a8087044e05242b981eb061e20442e48a8b01561b8c07041eb9c26181c0f58ac08293008c11387ef010e052401a8e131666391c3718ac1161a2b8a114c26300521e74094422780461fbc04381490fa6087601a8e130c0e15ec3f78c2f130e239c56086431ca23b2440285e10bc60f543b284cd02161c841c886b51a9905ee30387ef06dd052601a85c9075215bc40687d3026e0524345869300f62a3c354815502f238fa0a4c5c90752203437a87ed02921f4c01a86631a4605ec46f8b270dd105262b7806b00f634cc1208ca8826f1bd42b784671f2208a429f89f2810f00d470980230b92021c1d4856f101a1bd47e4807114223e44020865913ee02ee05d85a70a3226f2038c023026e15cc1d487d31546181c60a83ad131a22bc03841378b921bd440687ed19c60d7c07b408780461f4c01a8e130c0e1724043830f14ca2a8c60a8b831f92023453e85a1044d023617d83dd2499021e01185c9162a15cc01a8e130c0e127c0118665011a2a8c0438ae6811b008c2e48fc90ae600d470986070af6204404680e114fa0bec528833f029204dc1b8821d0e5e2b1c1c8839504d2335210ec02304ce16d209bc8110b921fb482e81371512169a0a4c39920161fd40a5824309ea263400c80a90142214443a869915c504de82e90e90b4e26ac31340e186be0fcc150833306620eec5af919b1b1e0862046c023102215cc01a8e130c0e15ec04680ab86be0fcc150833306620ee41dd8b5f072e0afc63b408da12200b43788a7c810f30544c78b6714a20b5c4a98ae324620f841ef8c4d08fa14843d387351acd02162bd898d130e264448888e7127e16442f18c61137602140554023810e008c6f186110fa215cc0468443006a384c31c80e1154618e42bd8611182a261c3ff88e7056a2bf42f085e30a52167c437806f1cc5044631c88e710060ad47a285e302d6233a070c443006a384c2bd831d0816203c15083991cd61ffc4c388e710060ad42f085e302d614a4467408d8ae6021c3cd80231bc618447198987011a239c2b982fd0fa21f4c0238d0d10aa098c53790911c261c0431c85e10bc61f0c15a844502223d1434d854f1372171a046c7d301c1021e01187d3011a110c04380e18af6011c5378e12810f378c30885730046021c4c689111832391c04684430746261c47387d30fa21d640238d0d14de33d470987ff19e2180c3b7809180e631ba046cde30046021c4c388e70fde1f4c3e8831d0c220df401a8e131c8e15ec31c85e10bc61334046880510061ffc15a816b0eca1dbc4c588cf0816237a046c0351bb6384a043ce470ae6)))) (q (q (ReplayFast.packedGroup 6 0x5440b439d802a1f621cac01515710dae00a8ac886bf00542e9425f802a17520dcc0151481060e00a8af0825b005457440eb84920db40214085995a0fe45ee404d802a021456f8aff0816013431a8639141603ac3b28def0c3a45fa075c01508162b7c57f8085009a18e45058635025a26344c38911115e2334075917f139e005457f8a97073a0f6456f8639141618d42058a6d008e438474b871b0216290489785fb16e2046c63e80d70372374a075c0eb06be2cd412f818309790d7e79f89fd04e20a4c092839519da220a0c1cb3504be26641b5818281d703ac5cb899904be17ec2729051077e060a12fc12507c602020c1cb8915262dc40c185a6825b005456f8639141618d457f8611112e197c33b8ae8809b0054308840b0e021e6c678865f17ae3cc43ff8803056a2a6c542876507aa04b4030840d0b3e228c4b1878106be013412f83af200247121d7c0150c2227143fa8c6f131a261c4c88199122224fc52084fd1fea0d5c2c78a5514da07343ba435f802a2f5c542880307aa11ec4e284a9075e1fd4637898d132206642088895127e29040688ff506ae0ce452a8a6d03de076a096ca1312722e0c3f887f50e561222042c01515be2bfc30889c51592423423d8cf10cbe02145058083075e0d7c02984f509ca12a40968af11bc2103679882b50a41020e2bc86110fea31bc4c68987033206444888bd516b216442d1808317ae0ad437f435f802a102c8e28b9320a102162bc86110e021e6c7988803010a1f0c4c38937081a1fd2042c0150c2233c432f880307aa3b243b28a9b056a37841af899f10ae2ba4042873d0fea12260578ba0811f17842f3816d011d11ee1d8819718dd022e65e85810116380c43b89210bc500a601486ca88cf1be401f85cb1dcd110e00a905f15ed104e1808346880f1ac43eb85a8815f02bc3914401815a026a1f2c4e312c90f8e8ad8b6a8307061c0c185fb2222026a1e7c01512322b221e1c4cf08690eb638984d30e210ea623588f6871306d461941d183a222f21b9ca4504b50dc63b3906107250dbe2c092290b450dae0ad83d286cb01ac03489a486c7346c02b435f88fa29ca18dc01900360c6a1a3c4d509a216fa0edc3df1e6219a450984130a42076c11540fb81a235bc2dd84912092358c19c840301f6275c0938dba867f121c2d3432f8602171a044cec501110c3e35d86bf0d3211ea16ac9e508810b4615888ce858b01cc33742c18e42280c3df42bf8aa626ca15ec7df16250abe2a5876d0f4101ee2b785bd00f507f673881fc84f31ef433c87be84430eb413c82fb04410a861ae89308517204c690880a85130bbc19742738ade1bac3dd40af815e1c82136c8130ff21fec5e08752815f09bc13480af0b4e137c780858a84d71c4c38a869d09f2149c48084d684cf0fd466842638e6a2602097c7590a4204ba120ccd7239d08fe15881fc846b18dc256422985de38d2113c0bf0f2d08763d387a30512140425b421b98ce3f3a10bc3f9086508460f086db1f5507b63c187be83d7061469b417b80fa0e4a00ac0151b0905d643a862482931d740e0413790de01ba094c57b12e9041e20a8165083104062de848b0dbe30f46a980d70b6d03e609f8af90ba503de03088a881d72e5c59a40bb86a615b42b38bb3173102761779164810f01bc0a58301022501c615a88ce80b70f8474f402f875a263460a87f3005e18344cd403587ba09e2017cafd08fa1482014c0d5121100563e9801480470b54568401580b61fbc01187d10ae601c42e6802900f200bc4068035010e005436e87ed06760d9405d8a9f0d9a1b2c04e872b03de0b1415f8ab50fd2112c3f98729131a283445d8d4d071e2b647c5832514f902ee011803500e200bc40685cd002a1b743f6836500b61f440148079010e1d94094409d8d9a1b2c10b801315690056011805b0fa201c40148079005e00d4043880d0b9a1fbc00a8e130c0e05ec1b287ed013a03ac05d8def00da159c07b8d1f035a04240ac869481ef1c8c7d787c08177027433185a7017606b43c38d1f216e364439140eb93463e4c4c640bb82121edc3498a8f02b208fa04ec1a7019a041a043c80d0b9a2ccc0d88371020e021c04e91ff030a10d43dc83e4813b0dc40d8880d13ce0f8a043c5cd03620dc408385db101a01ac2b383e307ca1a5429d853f042205642268f3b21d500d6011802f101a016c014807900e21f4428d8035002a384c04380d102f60dc42ed809d0157169c2b386571d3102760d880d105ce38d421a8ab102ae086c16081d5011b00448f34087806a0054709802300e2146c02d802900f217343e885b50cae03ac5f7817a806b008c038851b005e203402d802900f217342b987ef0dba2f8c6338b330fda34e447f85a70d9a0cec0658aa71c8616d433d872b0202027452d8f4b088500be014802300e217342b987d11c8e00bc043808d0a3605242d3803506e21f8c6a988ff01921fa409b80bb01ee301451a8dac806b008c038808d0a3600bc0a485a7010e016c01480790b9a15cc3f780ab006a03e412882bf058605d44e08105174a296c70984431586181c1724175804601c4046851b005e05242d380f9057e00a44bd87ef00b602ac3e891a904da45d401680f68293195c1c441378e5600b43918aa317be29f207cc573006a1fa43f7802300b601c4014802f011a) (q (ReplayFast.packedGroup 6 0x370c308880107aa13647fa81b90fae0662283cbbd08f5114e37689c70f7a0b2469541bf825a1f540968071000e114c20881830a02141c3eb8905002a37fc6e181bf081a0fcc1ad833319a63cf406c80d70d520d9c2d384e7024a12342db8f71089906fe34b8b6d1d3e3d1468783ed09c614842cf89071336166c1da80a9131a263c4578d3d10ea256418c8775037e13ea283c65f025a114c20881830d2e00546ff87d51b8618443eb8905098e2abc4c7857f0afa1ffc40089590c8218fc282c3e90933138c28d890716ed114e20886f50305001e20880711bfe017400381cd825a1f5c6a3900509a61ccc39886110fea0d3c121898d0296076469e8018800f102c229805d0822060c00a8071025a37fc24c831d0a0a337c18e840b0cbe37fc320863f000e233c74f40078afe2db46ff863f0afa190425285011d0e06e41f982a30b5e001c01c89ed12a222643eb8e9f120a1a846fc4007872a18d42bd857d0afe1a5c5b681cd173e25244aa871709f6133448385a9000e04ac0dd85a70102121c69241cd8afa15fc5b6844111e21f5c3168905039a1a840ec85968a0b1a5c66f89270c8218fc4a48e9f1f7a233a280c53919bd1266229865f00ba10440c18697002a01c46ff840d03ee1bec1ea83ef07da315c66f89ed0af615fc2be85790c7e25244a8859f0a9e146c5d489551182240c42e84fb04a206fc6be890504663ce452480c488a704b43eb804686e70164802432983ee0ca211cc2ad06e5066623d819916da2414269834b18de08e40a586410c7e0f7c0518980868f14ac74f407180e2351a08cc081072d01c6038847b0f9637fc2088b6d060e1ccc3988611068e0df480282ff060230544c68991122224fc8778f310232284c1ef84528757140428385051505013e027895f0e7501c603883478cbe0bf48024071868e01c4071840b1bfe3a1c1ae83f30a7236cc6e186110666065c5ea893b146205c2038c071068f103417d900483231b543944071825a1f5c6d98dc31bfe18440c88db3120a0bf432f83f31b860c740dc840b0f9637fc208807118320bf432f87c91bfe2db44868b6512222d0c49c898d145e1fd424c83990ffe0e3c31a8251054f1c5c115c4cd0b6d06466d9890505fa197c1f98dc3060e06e43e58dff08222db42fe84a312262d94488882f127226345098a2f0fea166c24c839906160c344cd8801207e148466b82b1054e473c115805c80e30c0417f82fd1b861ccc3e58b6d0c7206441a385e1124a24e45178a1300e2200a0c8cdc30f96036c4c387ff028f239c6aa404587e60e3c627905d085e33a40224119861211ec5b68e9f10023cc45cd88030dce1c940c1877b032218e4254886f0c1e1ba405483ab0232051c470472590021dec39247299936060a392cf311736167a38dc06903a2025a37ece9f03051bee0c18e9f08211bd66708dfe8de303ec06891090d511ba623d890516da20045cd86e70eca1dec0c884a9099e2d32373cf310dcb1f7c40046e382560e4236fc80919611b7607d86c38d521e2c7d046b784be16ca35acc8508f51aa631085e90b4d1a8619d834d1ac606e234ac80914411a261a681b8832f02cc0688dcd06d506460cb81911301133e48284cf069e3ab402e430788221cb420f408f924a0c144ba8307068e023a33cc6070af62e0c4928f168cef06042d3410386da10dc0ab810284372ebc10d466385fa2ee232ec2131651196e3d185010f4d19562e185a685bb06b42fd868c827704ec16e408f8f96023a329c49113dd176e1f985da815f3cfc05742f788920bda328c0511549175e2eb86628c63175c318400f8bae003a098c5d7026113ce2eb84f289df175c27745f98bf2282a2fbc5f71415188e89b8a0a8103020450541238246282a273c4e7141517be2f78a0a823f047c5054125824a282a095c12b1415188632e8a0a8c3f1954505461d8ca6282a301c651141517ee3118a0a8beb188450545f38c3e282a275c4eb141517a632d8a0a89bb137450544ed89da282a272c4e514150e6e009849114490cf617e884086370c6c3b1421d87ba0cf2070c39b01c1006e00d821c8bcf15ec4b845db86ba3882113c0c1044d17562c08be4832b0bf40ca438590260e122e9c35d195d034e0ad80d280330064521409799d6025a1a2c345098502de5b680b685ef217c17b44b58de612d2063c6e7018d007600e88288ba30fe460142a197660a82013c01b004d173e0348976853333b414c43698db20da22e6c5bd0d8517263799126851f1b64147429d8db60a7216fc05505bd170e2de8fc8883b111c706417982f2107221fc45b087d16fe6338eac8b6f17cc50545b18bea282a2d4c5fb1415164e1ff83328b173b845054573895a18dc10485728aeb16ec2998bf308c915ce06883610669156e20f8dff1cce0e52200d1e70801005600a8e0e81f3005407c4553802a44ba119c015046514e600a908c834300540d042f5802a0bd2296c0151955146e00a882c8503005414044fd802a287227cc01522fd13de00a8c64874300541d044df802a265226dc0151b3d136600a91be89a700548e244d1802a4682267c0152031131e00a90f8897b005485a4489802a3d5a1a7c015069d007e00a801e86f700541bd447b802a2aaa208c01515ed0dde00a837686eb00541ba4379802a0de2206c01515090f8e00a8814875f) (ReplayFast.packedGroup 6 0x204c17391870ada09fc88e82810b82060c91c836a8707159c30e8690851b00b420681cd07de0fb41ea8905006a001c086812d0faa370c183881308222db43958399076a266c290851f051a06c435583058dc6169a146c813051a169c12481a906f210c2146c2e7085e0de43568452839b00d409687d51b860af440041c3920a204c206823306821bb417781b91a62099c57c41918f8e15fc2be85b7099a1c5c49a81c3113d00d6096840d139e154c26c84111aba241417d847b16da1ccc39884d3103600d442388af1a7a39c4054883a811f0a341708abe805b00b46a340718d56169a016c57b021a0df4206800708222db4395802d060e1ccc303807100ba07341c1899b10da064418281a90f52023a182c411081a04341be857b005a0c1c399860700e201741c18b6d133621b40c881cd000e1cac1cd87a902be0eac5b28925060a0e9c0dc852506d6190c2f185e102261c2473745258f521fbc65b8524874f2db41d384bf813e0e521d5c0070cca0e0c0e6840b08221cc45b68733096e21ec183840d021a0df42bd802d0c0e01c402e899b10da064439582bd07361ea40af819f0fde218c48d83ab072a12fc1b58cb70a4a06e450a90048abb049c0c4452587ee204c74c85c10ada1a3c0698630897f15ec321880708e20fb429043ab839a001c1838411081a04341be857b005a1ccc303807100ba0e0c5b6899b10da064439582bd07361ea41d381b914b23b241b543a78c0e103480289db106a0daa1cdc411081a0df42bd860700ba2db4047c18303ee023c4a489ec83232db436a81910306023c4a443878ade320a13bc1b904ee0e521c1c02d00e2181c2bd840d0fae401411982fb076a0bd6054879e857b0c1c0038813005a10445b6872b0eca005436a87a90f7a1eec0af82ed0ada1f7c02b813313350736038805d0c0e10345b6847b11924012038c307005a15ec086840d000e10445b686ed039a0dac03880150e061f5c3568be3120a169c411824908f501c60e6836b060e00b4376810d000e01c43568be30b4e06fc124c6ed10260bbc0d48755193d01c6183802d0dda0434003872b037e204c177813f0eaa271c80586ab00e206bc38e41cd860e00b40038643039a190c303840d0fae241441a81b9100e0f5457c84d8839b181c016857b0822103438187050fae17844828613125104e660d8904821b10446d98dc30e621ccc17a865f081a2db41f381390c0e092408683a7162632045cd899b0ef6192429041399b66370c0968199039a0bd432f840d000e1044395839b07561b543d481390e062c4a09cc15f16da1f3446a838307ce0e1c1c08139057a266a1d5c65f081a0f9c37d439b800e10346d98dc3025a06640e682f50e560e6c2bc836b0c06204c1d585a90bee17cc2fd805707ae0bb42dd85b30c4e170433e9219241a07021d5c57906d6180c409840d0756014c0d785fb0d1e16dc2e083d7097d0eae32f83e7075640121cdc65f07ce0e6a250c19100b9112e1a081b8873715e41b586031b86197c3eb90051f8e016445c839b02b60eac2d483d7064f16cc2dd85c1016606e41a0832687af112c6dc43ab8cbe042c7e989470b6a23442e088af13d206e21cdc6030b6e17dc0a68fd3174e16ec2258f25092613c21c1c707162509262bd8d3d10ea1a7c3858709103a234a086c8d1021907364e78553120a103432f847b07ae10446d98dc300b22384087cdc308f610345b6881b1d3e22bc110410d87060e04087810d0e0e095c25488070c8e1482075c3d5086610bc0d8837880e3204c04e86ed05de278402189c7058e0922027c5e11bea19a2003d0050332001c09686d5082201c4075805d0b2e197c1d58be31bfe013c2bd8165039a099c08c812b0c42076e2d485f70a1a157208cc5a70016032408c416587361b0c5ff404f825a1b5402e83ab17c61cac1848dff009e18d431c8bff1a8e073439987310c22099c0b28911131a1fd41cc8391071e0204095897b2351059630884a30b1e16440dc844f10b2101c1ca81bb08a20062027c05d075637fc2d788ab112224dc486812d0daa0c2402e8b6d0ffe200c15a87650e061c143bc86cd10ee14940f7892121de013c60c86690bc206e40b286dd00e608cc0ed43ab8f3637fc1b585390af20eac2d7890d126e22ac877804f18920be43338da70ffe0ad42ac84a10e063142027c79b16da1cac2fe86111b86013c36f8d5f08f516be42a87030ffd165e07581688a4b1cc46a341b59b2606e2075c0eb03330c1c6a340eb825a001c0cc87d7120a1b6c0388dff08222db40da80eb06d6351c55e840d0af20e2443a8703186503ae1ea86ad0db62f8c01985a7081a0f9c32f80eb040e0a760f48367092205f40c085ba81d71b6c5a986d1092201940f081e880cb0bbc0758064836b04b435686db1a8e0be45f181b50b4e103414e820d01b23af217cc539100506d66ff82ef025a1cac3eb89050db62db45f185a710021d9438181b50f7e389473b86cd10ea0be4103857b0a26188c35485f68333001c09687d7120a1b6c5b6847b03323ab420686cd03de00d46ae4199825a1f5c482876518ce1e240cc81bf89b220020ccc47b1bfe08340cc865f01fa00cc700833906d614e40dc80b30a4906661ec8e1f172a06e4604836a800f01c40968411000e06fc3ea8dc30e661cc46ff80150822060c280812d0faa))) (q (ReplayFast.packedGroup 6 0x7bc4868b4b2151058e2bd803916da0cec1a98905014e39a43cf89a9121a245c18082ff169621ac7de8b6301da058c4254309895a0d6c376813f01ba010c2f8805684a7001c09680a3005a1cac08081cd176600cc36a8bff004a1ac44db87d7053629c482140ef805a0064051800710261cac096825301de04044db83fb03520364019869116fa100c5ff856d03ce161a077c2530032028c0038813005a1cac18480ef095a0d6c1778323827e010c2c189c686130fe420d89c681df094c0168019000e204c39580ef0f761ef42b382e70846043675c85a681df1cac003802d00324014184805d002a094c1cc88131c9a03bc17382c711ae1f1408681b90ade197c053834d05fa0c544558179119a13f48cc40ef8032028c01680070e56169c6b2803101dd094e09680190732001c01686d50dda1bac02e8079072a26840dc80310072197c80282fd014e0d3412988b310d20a2650a80ed02c605e602e82fd04a622c44ac894d0822060c34b8395008a15ec2bf857d17623ef400a849881df197c0dc841103061a5c02e83991026159c5e0869102f21094213833321663f4c29e85b10af64014022c0a7069a198a00cc0a3000e1cac00c8567008a03bc09640458e56001c00c806b008a0dac0ad81cd0306005415e828902590af62b388131a621eec17782ed0a82015c2f985170c860d14146cef507290a262bc86eb072a2f2c61c89490be6402c1e3865f1a9224120e6c0070ace204c39587890f761b540964045882204b434b81d3030500661cc80a3005a001c208872b008a1f2409686970d3a1a7c0c181cd0bfa40146a386d5157a01741b5872b0e661cc43d482db003206e41a68dbc839b1b5440987a903520b6c27b404586d615e4022900481df204c34884d1084e320a022c36b0732028c016800708221cac077865f20160ef40968dc301ba0af402e81cd037200c4053834d0bfa17cc28b8c1b0c86245c02288b514a61ac20e6c56d10260a840d88bed03061a441ca8c390be503be184836b073200b45d980a3000e204c395837d05fa464c48688ab01de04b40e681b903620d742978e1d05da169c1e880cd109206220e6cf5304a61bb402e40ef8732204c1e4856d0c521a4434581b101f206e4129805c8147028c09640eb976610ca051c7d5000e370c05186eb0daa060c376805d01d603bc301802d07f20b9c46b81b910261cac144828d017619cc482834d03990a260168dc301461bac36a81830dda017407580ef000e180c1ca83f905ce235c0dc80391efe24141a681cd0bfa029c2bd8591207a245a0e6c905037200c46c9865e81df0af41ca84110d2e18d477a836a81d7104434b83950c6a001c31b836b057a3bd2051cdc3000e00b4208872b01d6060c3b9802d0e56001c4098191176610446e180eb03061a5c39887330c6a2db407785a705ce235c3e281b90ade02ec339867b072a24140188f8f1c3a10cc32f805d06760e6402c894921522f2c5b18bb1100e0dac23783eb0dae180c25280a30b12198a0c8c5670a861eea077c4110306204c30f86591c9a0dac13985d5072903ae3d487b500d2187c0c0818516fa100c4828fb106ce0b6c19d81b50cbd011636a80ea8063001c409802d0e560fcc096804501de1b8c81f838f024a064402b82ed04c213042d38543006106461f980ef071e1b8c409856d0322169c30e84dd0b6d03be1f98813201615b40778397025607347598603021a16dc14684dd0b4d07362b6881306660ce42118425051a073434840dd90260a22022c72b0dbe370c01682bd025a001c022881301ba28b437682ef0ba2271a06ed00b0ada1b7c3eb89051b86204c0dc805d069a0374086828d0c6e1a44345818b0b7a0e5401c80a715010a3617382c70f810436805856d07e6204c6278339084a09fc2d6869081bb402c2b6881308220dac2c0864301ba0b9c88e875501d7060c3758697021903763eb8905037201741a6900b0ada204c1468691031606a4212842701d603745db428da0160fcc40981cd08462edc4df818503a71b543d441cd8ada1d543e090a10daa1e62077d00b0ada0ee41f98813032209d407781d306460ce421280dd030a1a420c8c2e705861f02077c3b904ea18dc0e98691084a313a022c007005a1cac09687d707e6204c0dc8411207e0e3c07782ed05ce09d46748045067210ac0be8eb30b4e18dc5ae40ef920a0fcc4098433035e06a400780ee821b323c1ca40ef87e6204c217835b00ba0cec21981a9035e062c07580ef216615b402b826107260b2c09881ef065a19ec3de85470daa1bac0c183950d2e27fc2ba836a81df01b476d82c306720e4c098916281d7017436f8dc307e6204c26085a70f1234c410c86eb06720e54059803901de218c5b28e88805b04b43eb802c806b17cc2fd8b75032100c629e85b6805b00d4003810d005a04b43ea8dc3060e204c15e840d08221cac48282fb038600c42f985fb2016015c17681910daa1bb40c1805d03ee03ac59d4191902634c43e2826722dd00c6206890505f600b401a8007021a04b43ea8dc3057a1044399830706fa2db439581cd07aa0a341cd81b912b622c44a68959074e0eac3d481830d2e00c42bc836b0c0617dc0c8872f09432f0c5cf43ab8dda12821d3c12b0c3e17da1cdc81303620e0c1cd85a70c3e1b8c348856d20150e6e0c783950362) (q (ReplayFast.packedGroup 6 0xf7c1f0881f0a4238bc4cd40f18822060c34b80151b861cc43998019025a001c01785670a3e17f423d802d0cca2db437584f901de244407887d7120a1ffc40083d507c2296c07c83df103e285c60d81b881f3147c036847b16da1cac48e8bbf103e14843df8579133615040548f19098503c62fe851f0af621d43eb8dc308f632144828c1506020bfc3ff8801131e19241ef89590472146c26a871680f71a5c6e187310e66159c28f806d08f62db439584f901de252c03d836b17960e543758d311d92094c5aa8c1d177d01ee28f866500f60e54078859908f61ffc400805b07be207a03dc06b0626034403d40f18a3e2db423d8dc30e661cc40778afd1d3e0f541ef8521133624445b680a31cd206e40548357120903be4c68346814715ec34b8911129621d404f81c513d900be003802f0c6a028c32c802d082204b401880eb99be060a045c411003211ec0458dc2817701540288630805f00bc051c12d0faa370c1b585fd003211ec0038411011617cc12980a3182a4012051c02d003211ec2088dc30116028c325864d0af226344c389110176197c27c87032326401205dcb6d01fa251409585a70546098429081b313360efc7178904814733c432f80fd128a04ac2d3826105c21ffc3b28015042a0b2a045c57916da190c04583b113360ad4169408b8c863b243fa8147130d00be017812c808b1244226402f8faa00b42fe801908f6001c208872b1b861ccc398804504a6022c2d380310546060c00a84f901fa028c06881b901760cc401782c301de16cc23580ea81df19fc33e9066805f0cec398873316da03bc078846b0b6616f41ca802f120a0d5402e80390bce0e2a017ca67005d03ae34b82a30e621ccc07540f1990a1a5c398873301de2e7c3ff87330c8e192403085211146266c49a83b11e3e02940c9898f132221344ac85df0e2d03be2bd8949130a191c71340eb96da1ae423e898481771a5c1518b6d0412017405d867f0b6611ac35c8cdf0c8e261205dc2b9058e06e413987c1072a151c33e8039075216ca051c339058e0ae42da867f0cfa1f02045c02d003217f406c808b0306370c208801509f203f419c81ef0a0e1fd44c6894b0941022e01680d902be01a4003872b0032370c2088b6d011604cc0d1814f133606241ea86e481171b5402282531b8617f423d86310a2e1ac43eb900503ae074452384ad036606e42d5865e808b17f4332805500a218c402280d90b4216ec33f867d0b7a022c36a84910f8a009601282950d61022e726801520ce1f0427c8297012d01166e1859908f610442d382a30062060c00a869709f203f4130838f07321ffc40087f507c2263440f894b1cbd00c636a89b68033028c0038813005a1cac00c808b0ff6370c0228691017615b42b38905176610cc21882ed05ce0cec1ae80570b4e06e401884f70cbe03646c9811f0311011600c872b000e204c04587fb025a028c01681a9036206e4018865f03a601141fc8421138e1bb4375815b20090116802841103061a5c0d881b9035e062c40987fb1b8601641d1886301d61a2c078805d142a0e54077836b0af20112078c30901f103ae0d881b9035e062c409856f0ada0e5402b8a1505da297402e408b8032028c0038813005a1cac2fe808b0bea18ac2bd82ed01d603c40c581b10d021a140dc826d020210bc19d835b06a6017448280a704ee1bac096410183521d941ea8b41100e190c2d9836a81e3001c045862b05da17d42bd802d0bfa00644098411086630b421b83f3176624141ae865f039a06e40c180a70d2e464c53040eb90261f14698868501d5022e2fe80190146001c409802d0e5604b46e1808b039a1b543d48bb30352473c219843105da0cec1ae835304a606e448280f106d6190c60d8d93121a197c4738dd9039503c60d486d51026040406c8bff080600940f386b08117370c09680190146001c409802d0e56022c1ca813901e2058c3e289c70d0a085a0b1c5fd10260b3417782ed00f2094c4d08163037103c62fe88130dda01e44d081b901e20b34176825302c740142bd805d072a00e420881830d2e370c053834d02b6197c1f98e6913522434489818b10aa20bc218822f061a058a078c6ed00ba0e5403c89a1037200e40c1881308224014053834d02b6197c1f9843303161a0407888ed10cd056e02e834d014e0e5401c8dc300b20e8c4318288827310440c186970bfa0dac0ad817903821d943d88bcb12922d9409c83f306e6197a09cc81311ae10bc0dc83530271070640981c10baa094e2f985fb00ad056e409856d0ace1a145d9843305da056c02b417983060dac208869710261f143dd82e70eca1e6415e815b8baa17ea045c183025a028c003881308221cac2b786eb04e61f1417380ef06d61e6472081b90eca1cac09f856f0d2e370c39887330bfa2db428f8541068a0af422781330bf631244cd84b70c8624344368bd111ce201c322808b03961c6408940ef8dd6204c2b787c505ce04fc720804104e616f436340198146001c409802d0e560064077812d04a6056c2b786eb0b7a1f14213869282b7056c184805d002a394c6e18399072a01e44d081b900720cb41dc83c50cbe241402c8179069a218c1f59075100d0cb60ad830900f226840dc818300ba0e5400a8e531b8617f41cc841100ae17cc0b187d7120a0f440538c4f1cd2) (ReplayFast.packedGroup 6 0x1e942d8812912cd074e379803f0b9219941f181d30ebe028c28a85191d39074e50c81ab03a6200c64083d50cbe0eec21841d38cca18d429c86390b8a13ac69381590b6d07462068905068206ec20f80510cca1cac2a9833b03a228643a18dc307c6074c31a863909d616a40a785b683a71554099851f08161ffc3b881d30fe2264449f8d0f00e619aa0e9c5fd0c0213ac05285f9081221220e8c0510376107c332841100ce1f546e183e31dda060c62282330db6014466e8553067618d406a8801039b0f5414c85b6839313ac2db4055807e1bcc2b185cb1a4e32a468240519bfe01440dd8a1900ce154c2068905068206e40d882330676072402a82e9038220020e4ca1908221d5c0dd8553081a24141a081b90362107c02b85eb0abe143c7ca81b78d1a170420f836b1d6216da0d1ca07095101466ff840d0376107c395823300a601443ea875f1b8606dc1b581c503061b6c3c681a30642064c3218d770cf2246a0e2cb0d1b0617ec30e84eb038906de1198dff0faa370c2068905068206e417d851f0b8206dc0c1876b10020fb41f781930af63bdc303898d1f0a244434d86991bae146a0dbc6db092631ca0d1c1b70f1a0dac2068905068206e40e485cb034507263c6836b0aa610344828341037206c4035823306763ba401f81a39ca2068a0ddc40d0466154c19d82ef0dda1d743a7873d037624146ff8341070a06e20ddc41104661bb42a982ef081a0cec4828341037206ac0e081bb17c61bf20e2c5b1024a197a0e0c3d507ce10b4805865e8377199417c41a3805225fc12985b683331b6c2e08e7720c6081c8ac419384a605f627581798c3a16da0b1c5c11aa503de320863f0ffa1e9c1428d8701ee04ea0adc81307920f2c1de87531ca615b420490391b4a0a2a086cf790cc1023679d808c820313ac39040f98dee1be417782c7107e1e2406340f18df20bbc0368565185220fa077c1a518cd029609285f88147104420f85391889022e1338390800f001c0cc405b837200e46e7402f952a0432016c5bb0672085431b400781160054003802d003200bc09687d501e210446e1873301f212b40dc8731030611ec05180a5129603bc8548b6d02022564642805a8203263c295880080b716dc266869702021c5c45182ab00b60182077c411005a006423d808b030604b400387d51b8603c407c84ad03720054052894b01dd040649a82a681df104434b877c814b1cc4399869716da255c4c680ef1e3e321440087ff0a3e017c293899b0cbe1e4438b889b04a224d412d81b3173e07241cc89491752304480240a3895a06e46e187310e6611ec5b680a5014611f407740a38af612b40dc869716da24444a58875014616842d981010b4e121c25f40a396da16f40518394814b370c23d87310e662db415187ff0c92191c07785211222266c0528e68827345f420840f1811603c407cc63501d703ac20840f181161044003802d003200bc09687d508f60054078836b1b861cc439981830d2e2db40ad80f917960e5207cc05d190a0dac0c186970ade1bac09c846b08f20d1422d8e9f0cbe370c3998b6d07be0f84290899b01f23b240dd809e82732db40c18dc30e661cc41b5815b173e07cc09c8e9e82b7252c6f080ee82730f841ef8dc30e661a5c5b680f91336378429040f987c2370c78f8ec90ffe263c32589590b6e08e44a140f188f6051c1b58ec90bee04ac2db80f1013e139c07e860a81e308140f081d5071a152204fc0810bed022e00c8db3025a022c07c81e500ba1b543eb8905069e0a5402a872b000e00b404f806903a201ac0eb80f11b8600bc0b183d7027206cc0ad85b682731b5423d813904f1058e096808b0daa1cac003802d0032027c03481d101e211ec09c83a482b72a6432f40f981161cac003802d003204b436a809f00d20744078847b01f204e63b2806b0366051a04fcc671d5a3e842d385671c321efa045c12d0daa0064016872b0d62022c018813900aa027a045cdb3025a1cac6e180190fae134c48286d50d6200b423d806b1946056c7e783a5099e084c20e808b0f7e197c16683d900b2238420a415b81e200b400c847b0eca056c3648c850cbe0ffc1c8817d0671056e00c87650e5604b436a86b100d6328c016847b187a022c0a3cc850cbd022e0348db301e2370c017802d1a460ffc14e85b701160daa078cdb3025a1b546e1802f003200b4003872b01e21f5c35883cd11be04e403483ff028e056c61e829d06ce0dac045812a82b7111c20e86c908c20ce425881ea828f1b5475683a5177e10743df41398daa319c1d28fa1115a0972078c12d005a0a6c0788c6701f33ab47e787d714e103c601680191b6604b414d806903a21f5c078408b8c0e022a078c06b079a0f4c07e8760813f1b546338ead074a3e8445690d3091e406a017cdb3005d01ee1c7865e805f001c0178567003200b4208872b025a00940c1801500f61a5c31a86750ce2195c078828d06d50096036806b0f121b5480483a510be1efc247802505e101ee0038411005a0064017812d0306005403d867f0d0e03c41ca86971b861cc4399851f00da11ec5b680ef12222f544a580f90af621d4753836b0202027c11a81b8820307146488b9e81f32db4208801908f600bc28f8dc30e661cc40c180ef122217f400a812d000e19943eb8dc308f62db448287ff1002))))) (q (q (q (ReplayFast.packedGroup 6 0x1a00bc8270f2212dc3d3883712d2005c47d84aa831b3c443ff80771001036e0248395031a04b43ff841f0382154420689051b8606642a98b6d00a208cc19d864306d61704131827303ca09dc4a48b83140e036c78889fb100109de2bd86350aa20bec35f846b135a16e4486891101661d2c4c6832b1e22281c06d879084e7060c36d827284c7370c20f8199081a08cc19d8411000e31fc400898d131e0c7c4a58b6707421e8c36d8263059a09da0e0c54b081a370c589865f0332154c0d880510466087c205833b042e10440038c7f188a20044c7863507da0fbc5b3895900c222a48b482cd05b2070413e85f304561c520c6c40d120a370c0cc85530092107c02882330676063213bc1e1040e091a139c1831626197c10b826d04c61ffa136c1e1040e47420b1c5c10c6e058a131c6350c860dac2e0816382c645620c6cb130cbe2db410f840b193a001c09682171e221ffc32486470319098617483b904d2483a10bc1b10326099c10b83b923f9085e0d88253037a1394805810900ad06f68a385a70c3e16da0c9c4eb0ca2064a0c6cc9d0e6e1cd4030859f115212dc16c83b514ae1e9a02fc05f0c9d01266e1841f081a241402881990aa6102c119833b1bfe085c024818d0c8218fc0de8f110b3d06f66e18dff0c22154c02889051b8637fc119840d0332102c10b833b009206340de841f072a15545b6821f193a1cd439b84b71a2e20044c78b6701ed097664582570f1a099c2d381a5019e096e095818884af322c79f872109d613b427282670b4e07ae8058a74837b190431c8635083e1d9403387fd02821c8439184eb09ca09440de82e50cbe02bc1338d72837b2db42fe86170c2a17dc25b810b015e1cdc82d865e831b107c1ca8dff0aaa370c5b68611018905063b88a00827b3c446878a010ffd0316062866b0ffe24e43b8876f1706281c3f88d0f04c5031668b86171c1101261f18dff1b860bec071821f0816062c0f58049076a345c0c68141026a04f44c6898f130e22bc45d8b67119a239c18c8cc10cbe03143ff88030eca019c1ea84310e42402c26685e509c9031620f83950aaa3c4431f854f110e21740ee8003037a031407b832a83d737fc20f80e30816095c320863f03d5095e6ff841f01c6102c117cf111a1e1ffc3b78072842f107c1ca8b6d01c6087c31d822f0aaa085c336893917062e4465c8a071e2201842cf88a9096e04ec39a861512d508be7188c6b1a2d085e5c88cb903d73c4403941018f1a0402090c6e1024102560d885cb0129031e063806b01e1079618f880083a31c8414984e500ad002631b8008839b04ac6f780ae8377015403a41b78ffe17b43334199881a112c48240bf818202fc28d416d86d637fc29c89c30cd90576049862c80a301440964109824a2b1c0ae80ad09da17e204ac03f1a4e19841088095090a10fa046c0cb18e501d62e2803f03a2074c08485a7011a055c4ea405180a2103411985530676241417d8341037201d4177874d0eba1d3c39e8dc30356070420881b916da1cac0cc82670cbe3d0c82d8a09100626340b6825904ae20045cd859f0e1e1dd443a419983560bbc395842d086a2be41dd87ab1006197c31a8539141206ec12888010b4e358400a4075881a24141a081b905f6014411985530676107c3ea8dc3033237fc1f181b7034a06ac2d38a1905c610440338cdd1a1e311403a86350d8a0a6428785b6836f1f540cc83e31bfe370c20f840d120a0bec02882330aa60cec68781b705c6169c03a8299086207941f3865f0776402c50c850f0822019c6228cdd0c6a07320f2cdff1266200c20886350c72079450c40758e560f541338933100620045cd865f082218e43b884bb0b3e0e8c7a1905b14122864439889d131a01d409988af1be506de6ff8437086a33b414f83d504ce200c1e886350c7205342fb4199883e10344828341037201441198553067606c40cc85a705c607ac21683d5036d07ae20680510332169c119841f03d6197c1f381b683d71f543958dc307321fcc4c88987131a33b42a98905081a0d040dc81b100a206642d382a3083e0bec1dd900b1432145428784111266311419083ef0c6a1a342e0828106d62d6443a8d3d1d621a7c2d8851b0216028442241b790021d943b58449030506662068905068206e42a981b10faa370c20f82fb00a21cac119821f02be06640f583990fe6263445d81b70e8a2864805814d0cbe0f9c50488030eb2360c5cd86350a9e062444680b31d8a0caa0dbc7d503d60a7c676840d120a0d040dc85530362107c208875f188a14542878635036d07ae2a98233081a014448283410372107c3ea8dc3033206c419d91fd03d6286402b84110bd614546c48c450cbe18d4371868d1d6217041b541eb8aa60cec2068905068206e40d8823300a2107c3ea8dc3033201a40f585c10c6e074c7cc824a83e71b8c32f41eb86d607ac1f38b370cbd07ae4018e510c6a17ec0f2c11f0bed06660af82fb0e560f5413381870cbe0e8c7a1905b1412200c4c6893310022e6c3ac8d83115e10443b284bb0b3e060c50c8873113a0664099807506d60c643218d9483a7033c0e8c5c50cc106ee0d28469019e0a7c905818880a306ec20682330aa60cec0288905068206e40e883950faa074a0eac03f00da05dc24385c5030620fc69384c919520b3467785470a62) (ReplayFast.packedGroup 6 0x37fc1ec80471c3e056a037c9250b2201bc0e5424d845e19a2125c57b0c124362122c7651d5908ce30184ac845313fc42d41f98ad2117c0fc420388f60d2c1a781b90ae601720ffc17305a1071e0e381fe82f30dac2bc817883bf196c0ef41f989ca14720f9c12500ad077e42d87a683ab169c09585f68387207c3ff419987ca1e020bccec1037105c617f832e82b730240dc415389ca07342fc412187fe0622022c04509e601ac29d8c0081f3139c0bc40f19c22146a077c57b0e02001c5b6885310ea201c4ac892907d61c4c1d6860908b103ae2b389fd169209c40a983bb0a7626c4348406d802601b47158274818f1b642458a2480f7091412386f9008501d63038c4680a3322c0fc40178eca107c033876b04ae060a008c01100f614e41198553002e0bbc028819900ea031c37c86f7107e080c3ff8a2b002901d60778075002201ec29c801700a21034119855301e203ac00c8dff06d6241417d86951f0e370a078c07b0aa6005c0288199081a03c41194075802201ec29c801700a20664119855300ea031c07c86f70306478c66f8723082101d600b8233025a03bc376807481df01ec008853917d501d600b855300a208cc77188091b8601ec17787bf140603bc1ca87c7002214e46ff807506d624145b6840d0e42104434f869d07122f542d18471017e16dc2fc82a30a6a19da077c5fd00a201ec2a987c7002214e46ff836b0466005c177840d120a0664071840b1a8e0934620831118da06da03dc07500220dac00b8051033208cc2a9833b036204fc1148af90732056c6e1807b0bfa094c14d829102423124488898d0fee001c3938f4f01dd048622780ef9bda04b203dc553002e08cc028881300f62784096407b8aa6005c19d8233033208a40d8807515f2056c03d900b08120f543b282c9100e169c31a817f0bed01ee40985f31f8e0e0c13340759a8e00442a9840d0332038c20580750cbe03bc1b5807b17aa077a077c01700a2154c0e1812c80f70dac3218dff0c02343c0b8407580220dac39f840c802301d41198553002e01440cc833b00f6048409685c115f2204c0d880ef05de1bb44f0863d070a37bc3f28637049616e4081801108c904862a982330332014400b807500f6103409080f181e21bb409641a589da1c82078c2ef01e21efa090cdff0eca37bc3c28b13034a033c32f8267170a062466e812a81e30bbc50180f100a61584090865f16261d944fc412185de099c4fc8def0f662582078ca03184e1ecc39040ef85de1b840788d8b0a1235440f6407b802e01440cc82330aa60cec03d80f11bfe03bc09081d50eca319c3c58cdd019e0fdc354825a83ab154c119801700f603bc37081d504ce31c40348c890539075624986ca8243069409040ef8676154c119819900a2005c03d80f1003201d4206865f03e6288407781d483e70f9c6ff86e105de24144048dc31626416c67e88030eca042c31a87bf161e1b2c2d885131aa10756206865f07ce0cec2a982330332014400b807b01e237fc370807505de28843e28c27171e1d946338a030a26061c0bf8db50b6103c637082ef15f2222c1c28c670fca196472c407b881a005413b8d47002a060c00b855300321044028840d025a01ec0e18dfe80f7200418f86110fe22e0c4a490a880eb08cc2a9801705de01440cc840d0676031c37c80f90dee074c41f8e950f7e478c101923501e215ac03a8ff70e460054589807a80eb1be42e48057035601d20e9c1a503a5005e096827d00ce001c2088db31b86107c0cc8233002e10342a9833b188a1bcc2e4803f03aa0dac29c8eb10362172c26580951a4e3ba402b818323fe055c6c181f283ab127c48282fb16da05dc2e28183050237fc0d88d2703aa056408642818d2e3bc430886410c7e26344008f850f9e252c1f682d5173d07560ea807484fb04b413e8db3002e01440cc840d0466154c19d828102ee025429c42818de6172420f803f0676060c3b58b130cbe20041ea82811bfe0f8c29c86390b8a0a240d584b500ae3d7c2729188851310c41dd810c85031bcc2e4803f0362172c265821700ae2c3402a807506d509f620f8017033208cc13e8281083e005c0cc82330aa60cec3ff876b0306025409642819bfe0dac6d98dc3083e24140cc80e3081a154c20585790c2209342c890ef062208bc637427d82ee318c0c1410d8b8a00fc08642779626197a139c2692226099c2f78b3c84c718e42bd85ff18b224ec49c8911124a163c2f08c450ffe04f422a84510a52339a0fdc25719161e340fcc26706090796275826681ef03dc400419b8aaa1dac4b4896f1222252c024893f1bae02a462c866f0c82070443e819a8093252c488876b1bae16443e38c630c82012200bcdb3002d07060fc80490d32171a024c1f90d761ae40fd884a802f107c02881990466012400b876500ce1dac0c180db025900262e0800881b71b6c3908f4f0d62078417981630051005e06d85fd0332154c02481b11b860e5420f840d120a0bec5b6805104660cec09680170766281c39b8ccd131a332c14188af17aa151c0c683190ffe200458986350642197c34682810b8221d41b58607014211b410b862d0d3e104200bc1990aa6370c4828b6d00a21034119833b1e221ffc4008b130cbe186400b818d0c3612da00bc61916da038c10f840b002e0ed43068ccb042e)) (q (ReplayFast.packedGroup 6 0x1cc31c806508f6134c1a380830ffe2f8c3b28e25048a01fa032c0730af637fc31c8d470c02241402782d900ca011c32f80f10822006404588b719ba339417f8301130e1de43bd84d50a36239c401816b039501960398dff120a351c16c804f0daa0bbc0328ebf081a0bec045873d036d022e2bd86391a8e104400c8cdd00ea1c3467240658af618e46a38601120a1acc3cd865f098e01645bf8aaf130e22e43ff83890e060192039cdff120a2db46a3804f0d660b64308807308f6134c60a898d132622bc4198321081a020c0ad81970cbd01ce6a38dff0c22241416c804f0daa1e6c2058073008e197c078815300320dac29c88b70af2321c4c6899112222f5449f8e9118362e7415a8d71009501ce6a38dff0c2224145b682d90daa01cc00c88b7131a264448888bb127e019475f808b081a0dac17d848080cb0bbc4828d4705b21b5432f84df1142029c0eb81b91d2a039c03241978daa065c0188621002704ac1b2801303b5022e35686a90115054e5f1816504ce04640348621011503c636a878304761cf412b872112f603543588b0504f9022e5f182670b4e04ac2d485f701a614341a2407385de1b543c1873d03da01cc12b82710d6212bc60f40738daa1e0c1b1404f85b2054c0238d47120a37fc0c1865f0c22013c23d804d182a10440038015131e1a5c4008cdd0ffe25641ea863513921c4412884cd071e0d542db404f9bfe351c308805d0306102c02784110032005445b8801131a263c488894b12b2375c4e48f4519be0ab432088cf01e20bec69e404f8cbe1cf42058dff1a8e18440c18f450222103417d8d0f05e6013c045836b05f20c7c619404f8af618e43ff82b50eca1c84266804f0bc20b0c039408b839a022c1dd900b03a213943c3832e8117022c16041119e8a102c18e83390af618e40888803056a24dc51888ce8117022c17386a8832f07346c783310741054e6a389051bfe054c23d804d0aae00540dc88010ffe0f5426c8ff50a71054e6ff8d470306241416c840b032e0df40a984110032005434b88b7100233744c6898f12b21c4c3888f4519be0ab426686350c82233c2cf85a90b6e0bec481812506ae34f402b84f509ad054e1778dff1a8e18440c186ed0e7a091c20682fb036e054c29c82f90ffe0c7e1ea8765048106de31c86110ffe06dc3b286791271054e39e82c10732402c121815303ae145c35842c1839a022c56385e90d5228ac133878709c1091e39e82ef1bfe351c30886ed00da0dac29c8579063a0df4205831f036e0cf449b419785de37fc6a386110306241416c86ed0cbe131c17e83a300b222844c6898f029622e448d893903ae256405080a71a1a3d140dc836d1d2a091c0f78cb3081a065c1608411002a1a5c6708e9f1a7a1412160cdff0e7a06dc31a85390b760ccc16d8b4105810e866c781c90b4e0d541ff839086731cf418f40df96ca181c60d80de863f0fcc0e68241072e1d9438f83390ffd09060e6919b0e461c840e881a504de13ac1dd831e80db1cf413083f3071609048bc8db100da402a1cfc38b048245e480584e7091a1174226438586b60fcc1c590571c561012120c3f31d0e0902045c1cd0b5213ac04543638e7a0b020ffce9f19be07fc4f6429385260d8a032c38500c909165eb87ff048a10321cec3f31d0e40fc1c78cd700fa10ca1cdc20b0f1e0fd41378d44871b1f7c69485208717365c2e88f6e8713239c4ee87c286e340fc1b886d31a6a4104815826714e90e1620681ef196502ee6d980ba821f36cc08743819b6618c2026cdb3009906866d981a086e736cc362436f9b66291a1abcdb313310d566d98d3a86a736cc1f143479b660eba1a2cdb30c650d066d983d0867f36cc1e9432b90260caa19ec60102210ce631a85a886631aa427585a8865f1aa42d4432d8bfa063a195d0b3098215b467b430d902637bc3dd87bd0ace0c320c6c18d0f4d023604682e2814b00a4052432187ba088218fca750b4d0c667e18188862706bc153430d85ce169a184c623031109366d98dc31bfe184429c83050499020e6d98dff1b8614e4041836a8483090481f43059b66370c6ff86110a72288c1b54235902606c470e823486070bf417d865f1d0e103217ac2ef16e6204c1ad82bb00f6082476d86371ecd0bce1da861b0152052a178c3b50c360bd2174c0d1195a08d20e6c1251a3e0732163c399058d0b968c9923e85c7180c2da42d99b660e7216ac60304450a9e1dd82a685a7204c177835b057616fa165c12b05930e9c4a2825285730d7429782b906610b1e13385a7035210c2077c4110306005434b80ee85872da449442bd8c860dba15dc1a907f610d2153c26708650a2e2de828a83ab18e413181d507290a8e34f833c8097284c33386690ab2012c039427384e613ac328429b976624c20e9c0d10536074c656833e853f1b242dd429b8b8a2c0a0e4c6a9039102266c18cb319320c0c1f38088852b396c69682870e5e3f0c27685a883ab1ffc3b28cf8839307240ea42918256169a146c4ed0ca61132145c5a10ca902561b6809485131c343878605073e0e020e7c001038e32ca016c2bb039e00b2140c31d0816190c5ce8e51056a0f544678cc3018509f628584ee84ef23a4389406f96ca01bc6eb86a684eb001c73a841084e308ec3568eca80df15ec5b2806e84b707bc7e7415b920a) (q (ReplayFast.packedGroup 6 0x6420887f7131a261c4888d3d10ea233478d82a2811b094c6a3805911722db404680fd037219fc33e88210f8a0bb423d408b809e00a430f865f120a351c01a80e10372029430f8d47120a197c02c88b907460bf45b682d90daa029c410831508f622ac409807f011606a44668691081a33042b683e702160c9c4a085b081fb168417189cd0819038616c804f006a2414014803702be351c32f805911c20bf436a866501c602341b5857905e2038423d83d91c9e33c40608c8481c30b6436a808d034e187c6a389050cbe016445c881301fe1344206856d196607bc7e787ad0bee16dc08f817f1e9e286c02b40379a8e197c02c88e107460bf436a82d50ade0dac01b85fd04a624540dc80fd08f613e41ec8e4f0eca0b343a8403785aa187c6a3803703720296070847b102606a427b40299a8e241432f805911c20e8c17e8b6d05b200d436a804f0cca029401485fb0eba1ea423d84f905e60f6404c8e4f19e22084060d04b05523bf2014c03518ce351c482805911720b6436a804f018210347d085a705b21b545f180288183096c65940a598ce351c32f805911c222e41d186d50d661e6c712836b204210341f38a4b193232cc0dc80c101fa11ec65f810f17360a940cc40378ade351c02c88e101fa172c23d83d919e2412c31a8748804b023c36a8c67006e02942fd82530eba00940e685a6814b00dc63380a502921b54014c61d005100de63380710daa15bc08c82530ea20b841758bbf006e086a08cc56f032e01041478118832f31c47fd861d01f2081c04f408f80e2052436a81970c3e04ac04783a70b5217ec6fe8f4f0eba1ac41b78d8b0e35023e0d3812b0c3e01ac36a856f0b960da416e868d0eba17cc129894507fe023c0f684f10b51065e36a8c67032e00942d380a50bf6094c3ae81cd85c21ef434187be814b319c36a85a7029200a405286d50eba099413c402580e2052436a85670c3a00a42fd82530eba1d44012808f852e023a014c0290b6d065e2b785cb06d2046601b811880e301c41fb82ca80e3204c36a8c6700e206bc0cb407190261b546338071032f1d743dd87bd0ada2dd2038c8130bf60eec1c1807082cb204c06e900b0139052636a860317c605240b2811902560e9c0ed85fb0f061cf40e841198daa086c08c41498daa2f8c30182d50d5a169c09583a70b5217ec1298f4f0eba3252046c5c1011903fe1ae81b110260e0c14d40fd8ade204c720818f0c3e17ec1298c670291022e36a8be30c060b4c0188bb302ca06a406c8403061101fe40986d5162e08ea01ac04f05b2022c1be8d4716da24140c1803508f601fc1b58579043a10340738411000e005434b8b11131a263c26d895905fe27245268de1100208e412883d504f60e3c1cb8125067d039e39e81cd032639e407e82c90b4d01fe6a3803509a611ec0c189050116013c33282d90b32180c10c8411000e005434b8b110242263c4708959013220043ff871107be065a01ac183120a022c02782d900e6104400c8015006a1a5c02e807f06d615e4073839500f211d45e58c8d1292253c415863512aa220417d89c90b4a103412880b3096603fc1dc900b06be094c2b6842881cf017403f836b0af201cc20886970032127c2b786eb044a06e4020801d1172246c4a480e7081a0954262846b0489095622f845b2016415c2598125233a0202122c3f30b4a1b040598e7a81cf0bec194401d8af21a5c5b2895512ea2e3460d871105fe0c04281843d003901fe03980190822180c03f80e7072a06e40538039048a218c4a480ed193627b4059840d03de2fa2122c0a70d2e2d945d4895513921c4412884cd0b6e17f42fd82530b221d7437787cb18bd08ae34b81211292326c58f81fe82432e0c4aa87f10e2217f411540cd9b1e169c30f81a7019a0482120c56f08cd086639e8193039a180c2fb85a90bf6094c27681d104d237bc83d83b681ff0fcc40981b106ba236c70e80ff086208640ab8f3a844b204c72081b1031e187430f825305be169a039c73d0326099c1208def074e17cc1398252806b03743768073201617ec3ae803481cf180c40981b11d321704347856d0ace094c80582670449022e027866505b2351c5b689050306197c17e8059123625240a980e7072a022c1b5857908ea11c417882450822006400a8697173e09dc42a82ab04aa24344638f1b096d09161b585791a8e241402c891b05b2039c1ca818308ea46943268471048906de40986ed05de06da122c2d90e7a241407383951026351c02c88f911720bf40c186650f36091440087650efe2784390805d09d62cc4421840d03722ecc15c85d2848b204c1f3801f081a017437682ef06b606de15d8064832f149c40f408b8c06166416c89050cbe039c6a383a305fa19940ad840d095a06e405384df02961cac00c85fd0115056e02c88b905fa0f9c5898df11a2223720a9cd4700b223841d182fd16da11ec179882107b2321404c841717361dfc53540e79a8e0e8c17e818300fe039c1b58411003215e434b84db0cc6263405387f7065a06e2073c8130dd615bc39e8065070e06a430f82ed04a61a4203fc8130c061a9403f85fb0eb9022e301817d0b6e3c9427685bb01b2459c06b407f9026180c352838705da094a039c2ef01ba204c80584530eba06bc1c182a680cb1cf4186404f85b2013c36a8d471bfe) (ReplayFast.packedGroup 6 0xe5402e865f06d6103420883a307ce181c3218625117e0bc448888af1a7a3c6c18d40699f1615ec720818f0c6a17f46a38b6d120a197c206801908220e8c1f387f70c4a05d44c38d3d100e1a7c46688e70511018e027801300122be41ea80539ca20daa018c031008b0094004801305b2351c482847b06d62bd4764898d0eca2f544f583a48063002416c80250daa004c027881305a600a401881a907f6014c1af804500c6034c1c08d7f0ada145c3498407030a100a031c1a9102609fc27b818120ad014e16c804f004a0024409802900620fec16980410daa15bc147804501e207a4201865d1d6640fc1a19056808b013c16c8025005200dc00940318daa319c8108fa1074a0d7c2d3848f0a7e407434586930f7605543ae402985a6204c0d8835d1c3a00a403582a080531b5463385a70d9a0e942b38213091e1eec875875d015a21c2005c8af062e2412004c2d9004a004c027802900160024018804506f6023c4828b6d081a13646a3847b03720bec412404585b2013c01280130052002c00486d50cb2088c021803100c60ddc108806900a61cf43ae874f1a3201e43b287af00de093c357804480f3047473b8fc30136055c04b40538086018c1bb821100d2014c3b2878300de1244652829c80df3f0c093809b0162054460e818880c70ffc01940538daa2f8c73b8c89024e3f0c04d80b102ae014c27784610d621c8438d403185b2013c01280130052002c004803680170b6436a8be318ce169c018820f11fe002c7128e770d5a0994064807906ea01bc01b808b0eba018c1cb408b8daa1efc20e8406806f241401b865e80df1b5473b85c1019604142da80ad0eba09e2014c2d9004a1b545f18013009e204c01480690352196400481b91a8e24143038d93014e197c7348267049224445ff80f1131a01bc0038379058e1fda037c0d908061572004c0690daa2f8c004402990261b545f18c670b4e00c410788ff0016389473b86cd154e0b9c3568e430ada01e43ae83731d8e0de42e080cb14750096009804f05b200a46a38905004a11ec26980550e7a01bc1b586430b02181c7648af50eca261c39088e7206d01be39e8e7903062db46a386370af62bd410e898d081a2444037808b0b42170473480a70371022e73c8def0b4e3cfc3908f2509d228da037c73d1cf20a2a02ac18316da351c2088007002a1a5c588898f12b2272422b871115fa337c74f82ad09aa17642a781710bb900960c1890516da351c014837d0026013c16c802506d6190c2c08607006a0e5423a91a513ea246c48f8451124a25342f084cd0baa1af4208806f0e7a057c6f78720806b351c303836b0c86204c48286eb006a06e40538c1b00e2243439e806511ce04fc0d481cb0216022a01ac6eb0ade0dac2c08813030624140c78e410362059402a83f70302022c2088007002a393434b87bb19da00d2045c3f70dd61cf48cd81e70d62117c22d81ea80ab39040c786eb06d616043218813030601942eb8411000e00540c886970eba33b40a7880707aa00d614c839306ba094420682fb04ed00960278813030624146a380290026199416c879b004a0e5430380550372029c734890d1226245c5a588e7105e23f443580710e7a39e401a863702be06a412483f701161a4402e80bb007203b40598189021604740e58e6500ae191c2668511011a0f04235844d024d01c66a38e69121a2d0c2bd818316da104400380150d2e30c442a871107660ed417f8412806b239c2bd881316da351c39e8065006a37bc376851f052603ac057872100ba0eec81f84cd09d228542068e650042058417d80b880ab0c0c02a812908221cf473c80ab07ee01c202ac94911720c0c7438165081a01745988c9b07aa1044038873d1cf202aa01fc6eb0ade172c1208b3f007e0d842a084cb0b1a015c0d68054811f03642c9408d908600e40fa82b30d7d022e1fb81a9102615b4100900b015e10c482b837880e319640d488130b82033c74c868f031215b40a78380806b37bc40985a704ce0b9c189875d0655009601a86eb10260094038808d008208c4045900b08464912046c0250b7a1bac2b788130992132c24383810b4e0b9c189408b902639040d886ab0c6d01c601285bd102603741778b73070206bc29b83128053013c33289050306197c0a9865f1a8e241402c891b030600a4009804f01160e540388ea706d501c60d488131a8e016445c82fd0306196401b85c11d32033c038868f0ada0bbc0818380811706a4409865f1a8e241402c88b907460bf40c1806b006a0dac30389150372063c7208241017606140c3805d1ab210341ae8871086205641a040358352204c2b786590b7a1a4a014c04f0cca24140c1865f02a60b640278013120a00d41ca8d4700b2246c45c83a305fa060c3038ea706d600dc03886ed005101c602e80791ab226842064037836a351a01acd4707460bf40c186650dd6181c0a9802980ca1044003801501de1a5c2ee40258b7a15bc4098ed70d1606bc31b875d05ce0e1a009c04f05b200d436a8d4716da2414014814900e2023c012836b08f606e430f8793081a039c0094029920a351c16c80350daa013c332865f05fa01641d188e10052057c01b8395011617f42fd875d011a0dac48a8dbd0af2028405480a508f613e41ec8e4f018233c2052cd470cbe0e8c17e8b6d00fe)))) (q (q (ReplayFast.packedGroup 6 0x10042728344808f30d442f40219bfe001c20f81830ed601240038021097a011c20f81830ed60d4c6ff89051a8e01bc0dc8611014e01e418e82fb06f2052c400839907aa10c42178cd702f501e60538dff1a8e184420f876b06a6102c2068079047a0e7203cc6110f921f2c251890d16ca2d2c49c8f4510021aec51782d080df16640038021097a107c0c1805d0ed637fc4828b6d1a8e102c07183031d0e1034788880107de1844179806f18c6066c31f8e3d057e2602037c1f70ed63d14037854f009e23cc02ac98d12960c3a010c007083e060c3b58dff00420126619836a8043087c0c182d91bfe24146a3840b0c2200840dc80a700e6197c024840d004a277c2bd833d1219012648280a71bfe351c3088007083e060c5b6840b05f60bcc03c8c63009219044b4898d00a901e66a389051bfe184400380a705f6052c1d982f3083e060c3b58b6d00f225b43ff8801131a190431f83ed1222252c00584e30946375c24e88f508821f3c3604079896e01ba039c2fd0ae100866ff8d470c22087c003841f03061dac4828b6d0816038c18182f300420e542aa8c63193a190439a8737028612dc33788a7127a2d9c03140219a8e2db44828007083e37fc0c1830303a610341798611043e1dac205807312ce0afc78880210e6e0ecc6118283048501ce5c1804f00df343c7888f450b3d01b61ae81b1176e0a842ed8c4f2016084c2f980f921d501a6111848b0cb2340202acf1100a90196015849480ab281c02a40318b7a00c42d94063850a04ec3d3405f8b3e0b3c0ef405592da013c0a0802080a70b3c467404f940e25b42cd84b6809b05cc46c892f00be0fc2025c3a702fa169a01fc36d0362085c3a38a1904a60eec084402986da06c401440358c9a35d2014c6f303760432012c3f3071645e42f484e7091a004c35b4021896e209c0c640198766077200ac60713b21fc2004c1f320ad001e0048011000e1acc00a890508f6133c1a7834b0eca319c02e8489037238041ff8146802b0054003800900220b4c02e8019003f1a24482401980120044003801500520b6200ac0070d660024008801508f6133c48283490696319c02e84890372380460483d505f100560048007002240ec02e8905069a06e419d82d90daa005432f82a1202619743c490eb091e0e9200ac009000e004481d8046800f0024008833b004a241400381b9069a0d2c02e847b05de204c16c81b701ba1bb419188130eba0dcc0d78bb3022a10da003c01906d6060c4828d47004a0024008831d0676038c00a834f08f6017416c803f072a11d42bc8de1003e10440038697162226345ea894b09b605bc5cf82ff047e3a7a00fc579072a378423a831d0e7a007c48d816f1d4e169407380b30cbe32143b2877f066a069437f82050041007e5b68d470f36016406f80e70cbd005600c836b0012009416c80350af2060c1ca8475120a351c00f8411000e005434b8b631056010e4a4830b1311007e2bc84750012004419d8043102606c470e805d120a1cf4025891b1c3616947538635016601cc438865f19de007c40087650e4213ac2d38bb30311012e5b68d470f36016406f80730cbd00d600480110676009416c801906d6060c4828d47031e17f42bc80350cbe0e8c0258411000e1a5c172404b8dd639047d88064806b009416c8019006a0892022c3f31259010e40982ef0012004457c809d03622ecc08a86ed05b1009600c80090022351c48281831bfe0dac01281b9069a0d2c02e847b05b21844527865f048e464420840258032351c012847b09a6020a012c2d9003214e41b58dff030624140048011004a0e5402280470086005461940438cbe351c0048043002101160c184751bfe351c0228007190d011620580e31bfe351c308837f048e2e546f083110152197c1f583e90121009616c80191bfe060c4828d470012004401280470cbe010c2808410808718440884025893e102c07185391bfe351c3cd861119be1044123865f004a1dfc3ff400d871e0d9c805812b001a020200cc009002200644828203120a0024008833b102608d40dc834d00ba0bbc15d82d90dda06dc06e80450086160c2f880a70c6e169c02b80710ace094c5e040458ade16f409f803105ea1abc15b40198012004448282d9003206e41a6834b00ba11ec022804b00da029c038404b9bfe0b6400c80451a8e180448281b9098e2da44c6404580120cec008890503720d3402e834b08f60bbc02586ed1bfe351c022865f0c2206540eb807b049e082402186a9006216ec06c80d70b4e139c009401985b2060c4828d470012004400c804f08f6134c0268054809f038c6ff831d08163a1c32f816916fe087c1f483eb06a23d1429088c280330cec00c847b009a0054605880080333a1c027865f003205a2027c0d11d0e021432f404b840a1d6a022c3f3073d00de3b986971a7a13ec12c85c68063120c2438bb322f1009602c89390b0a059c025401982360bbc37680d10d5216ec6b18bb30a82123429987bf0eba048c200401389063492004c0450062002400980191a8e24140dc836b0a8a103200cc0370062004c004857b004a013c16c816501e2241420680190822351c17d836b0c86181c6ea80750e1a1ffa01bc0310012004c01b80631586014a031c2d9009e009403f8031002600240318f8b0af601a46a38b6d120a) (q (ReplayFast.packedGroup 6 0xbcc622893307de207c5d58523199632744b383b30c32255409084b904d61a7c4b9404d85aa0e542cc837d0cca2db46a3840b081a01940dc8039188a24cc0b9804d009e26344c788fb16ce11fc02987a2807f180c36d8ebf007e01ac3f080d5066e02042d4403f8db6125c24881db025602042d381e10b9d00d600384bd0cbe2c4c516840c80530b64007800b0052005c80580350326014201ac01720161d1c50c825300a900a6014836b05b2003c3598007083e24146a384bd0cbe087c17e8059117200d43ac8b9100c212ec4478873145a10346408c99039e02242ce90c680530b64007800b0cca001c4828d470b3200f425e865f0056056c206400f800e107c0c1800f06d62c344828007083e003c014865f06d6060c3b5812d0016351c205805f072a2e44631864d007e0c1c2088bcd00f23a7c4a488cf12aa0ab44e4403f86d60e5420f8c630c9a2e4423a876b16da351c004805d002e01cc20681f71e221afc2cf89491706013a00bc5f300f5002620f836b18c618d401f801706be094c03d800900ae10340d781c5204501ee3a284e5032606f202fc905000e107c007802906d6060c3b5812d0016351c205805f060e104403c801d00ba2e443ff880103fe1934467894b059e25a413a407983061a5c1b5857916da351c17d82f309b63e1466f898d0c321934325838d0345007620880071a8e0c1c24f836b083e060c3b58665120a2db4205840d06b206e400e8de11236259c0bc8801119e361c15687a5034227241da83b312ae2444114405f893e2414003841f001e00a432f836b0af2060c3b5812d001619945b68d4700c601740228073081a0bec0fb8f1105e6315c400869b07de01e44b4898d1c7a013c5c8805e80f322ec4a58f39044e1afa039d00b001209a425940458be60112031c01704a60114805805700ab0494549804a808b1d140fc402986d6060c5b68d4705fa0e8c01a8759172204bc4c688af09b60c5434c869b0142146a007c007083e060c3b5812d00162414022802900ba003c1ca805500c6351c2bd876b16da0bec7888c5710021a6434d83ef18c6191c2cf851b009e02847844063872a0df46a3840b081a3a1c3ff81b90c8e192405380391cd2244c41788011bf2233a02ac37d000e107c3b58d470816180c01e830704561042007c007083e060c014805d008a0df42cc876b025a002c4828d470816127c0318055081a003c18384110ffe20044da89d10c92233c4a58fbc80ab1dac5b68d4703ee3c4440083ef18c6191c271859f11ea0154027400f800e107c0c1876b0ffe18d42de85a10b6a16cc2e1828b090609bc6c780d703660534007406386fa001c20f876b1a8e102c301803d060e104434b89b50242252486581fe807b01bc01e81e50ca100f603783b91a3900a6022837d0b32001c20f81830ed604b40058665120a351c20580290372029c01e830708221a5c6b689b50c0604844a487ff100207fc78883ef103d00f60dc80a7043e1dac3328b6d1a8e102c00b806f0af6181c01e83950b222434489891712222d2c5b3886b131a1ffc400847d0b36013c31a864910f6229c2cf819f00c60ac423186be807b15ec053821f0ed619945b68d470816127c039840d05f60bcc63186470c9234a425d854f0b3e21fc41c804f033e00f44c6898710ca02e405a80e880e71bcc1c583f30b9a116c8bc406f8c06162a014c0450b32001c20f81830ed604b40058665120a351c1748029060610341ca806f0c0600fc18384110d2e26d409088b912921ddc6f881c280df351c5b6860718c6191c324876b1e22153c2cf804f131a24444a58dd703810116003841f03061dac00589051a8e12f432f8b13081a1ffc40082e906b618d41ea81b9080a029c03984df0bfa181c183802189da16da00bc74704c1002e01082d9000e0d4c6ff841f120a2db46a3840b00de12f4005836b0a72028c6198017081a0bec09e82f3009e31ac126401787e6351c3088007083e24143b28cc700fa005c0dc8c1b121e039200bc35d20260b6c02287451a15002e003806f097a01746ff8d470c22008416c841f120a2db403d840d05f63c441798017010a06e4053807907320ecc0458307116e1ffc4c686410c7e24440058dd703b220f2045c40d1bfe351c308808b072a15541318c9d0e5607ea045ce25018e33641fb8cda810b351c3088007083e21641ca855504c63274395830719161aa412e4017800e107c3b280671c4a0e54131801714320eec0928ac700ff0dc4137823680f7001c03784bd06a637fc4828d471d0e06e403c8399073901e605386110fea052c4c687cb1222128a037cdff1a8e184401082d9000e107c4828b6d081601bc1b58539008e103417d830505f20bcc1f683ef045e031463783b30a9901be01082d90db637fc6a38611000e0d4c20f89050056103417d82f300de2c4c32f80790372029c0a5839900f60e5412f8263144e124c133838f07220324148407b800e1b6c6ff841f1c4a396c5a9820b00f61e546b48cdd00d6035429687db22c616a203dc40d050e0754310829480f3351c0038b130cbe184420f840b01c605dc1ca855504c601e418388b70ffe20044c886410c7e0fb449f82c480f30db41cd81c90d52097460e829880df1b6c6ff8007083e1d940338e251912112417b8e77072a40ac1318fc30c42188c29685f70b52) (ReplayFast.packedGroup 6 0x11ec48280070fe6305457a83070bfa180c010860300de072404f8b2b03c63082001c0070002107c0c1876b037e001c20f81830ed637fc6a3800109a611ec48280830aae18440dc8c1510021ffc4c783d50c6a2d9c7fa8e2d0ab60b5c02e40018012000c00882d90002007c516805c80030b64002836b000e00240008003002228b425e800b00d9001600480010006004416c806500560012004c12d030600040018007083e24146a3800d0372007c02e800f06d615e40098395161a11d400a865f00120c1c2088bcd008637aa00acde10ed60bf402c882b1236252434c869b1e461d6405b4013801a06e448280010006007c02e800f06d6060c003841f0ed604b4008831d093e004c32f801d1d92018a009c18306d615e46f0876b16da351c17e8059149e246c30c8b9d100204bc38c898d11d6244426d88e51719003e001800d003e01740dc8183000e107c3b5812d0002004419d890516da351c007839500260fcc047838b1b2e313c202851f0cae123405981ef087216cc05380150c0e01c47348d6d14be1c041c2890d122e1cdc08581311696239c732809302661aec34d89ca802b123432b803d01f2139c31790f48027060c003841f0ed6000c006801f00ba003c1ca81b900021994008833b120a351c32f8059074623e44b380a710021d641ea83eb080a1fac20f876b0ffe16646a3881f175611cc15784a70e560c1c227828c801f000c00880010ffe18d4018400d800e04b40c180010006004420f8d470362003c1ca800d06d6004c25e8b0d0bb60e648058017060e104488687f28027060c0078395001a0dac23a8007083e038c3b5800300220c744828b6d1a8e102c10f8351118a232c0278de118c62634326894b1ce60182006c0070002000c00882e90019003e00081b10306001c20f876b025a000c00885cb06b212f474385db06d6402c76480010ad2060c09685f3008a04e4346400185b2000c00880011bfe001c19d841f06a6003c1b5804700ba12f400f83f3189e2edc1508a95042602cc87583c3091e062c0d580f501e6004c1ca8555186e05b4208858114320402009c6d9199d003e16c8001000e000c008802b00ba007c006ce870979001600f805c8003060c6ff8007083e04b43b580491bfe351c003841f0ed62414205800f000a003432f839500b200042aa8c6312ce03da007ccdd1bfd00366ff8d470c22001c20f876b0006004419d890516da001432f84bd098e0bf402c81d3131a263c49c8801037224444ac8a2f0eb23d141ea87191bae153c2028903002600dc2768410800b000c0088e87003e009402e4003800e107c4828b6d1a8e003c359800d00520df4002836b0c863ac4208800b081a000c3ff400b800e351c20f8eb10822190c2c089050ffe1d943b7867912360a02002c01500ba00a41be800d05b2003c0058007083e24145b68d47081601a41ca80050c0e297c00c830708221ffc77b8c9d1002191c324898f16ce38f48b482cf00ee233c25b82fb05e500666a38069072a01743038a5f16da006420682fb1e220bcc3ff86470c92167c02784b7131e2d9c71e401980321ffc66c863501b20a7c8214005800e002c00782d9001a00a403483950b32005402e837d0d66199420f890516da351c205876500ce1da43b8876f0af6006420682fb05e6000c3fe864902821484030804f10f2263443288bb10ea0c940f8884f164a001450a86ce80070bec17986070af61dbc3b887690eca19e445c8df102820184437804f131a261c43a88e70396178408984450006213a00ccd470c0e15ec03283f30372325c0538d6d0b221cac48880af131a3a8c03f40158052003416c800f0016241475f840d00320dac0138ec906d6190c2c0821f06fa1acc003841f120a351c3b280670ee21dbc01a80db0e5600547288d6d02d604dc0a0403586d6190c2c082fb037202f41e78e51057a248c1f788c100c23ce444781c6804f351c04a854503710066482800f00523afc20682fb043e003416c800b000e107c6a38035004e0c1c20880390c8e19243038ef700ea20044c6869d0d3e0fb4457851b0b3e028451488850032052a01cc0350ffd009e75f840d05f61b6c10f8d47073609b40b181b90af60bcc0538e691ada243448b873510aa22d40138316806b1b6c3b28e770d9632242248493205618dc13381a9024e0c62014c00d05b2003c0038905097a197c014836b0c863b24640876510be1032014cd4700b222e436d802b081a2c4c5ed8cb2801b0b640078007083e24146a380290822019c01a837d007e0dac5c8800d05f63c4462282f30c9a0132006c00d072a00fc1b58007083e2e44028805d0016003c16c802900ce00d41be84111a8e0c1c205840d00da06e401c8c450c9a24cc4678d8705621e8c24d822c801b014401f836b0016003c16c80070052019c01a837d0822107c4828d4700a61934325800d081a0bec78882f30099003636c83f300da0104006821501923172006c25507e61b646ee800d1a32101a029c00700521044622841e80a300fc1b5800f05b2001c0148067006a0df42088d47083e241475f840d05f60bcc5c88c450c9a3c44026c57905f62db46a3859f10de013c08b898d132634f443a869f017e057201fc00b001e0b64003802900ce00d41be84111a8e0c1c332841f120a2db42cc8603007e017402682fb1e22))) (q (ReplayFast.packedGroup 4 0xf5400980091cd6263448880170496005200bc007083e2eac79a4015800e00046a384d31cd6261c473898d115e181c2bd841f08f6241425d859f10e621fc00a85e30c721ff40ce801b106100566a3800109a6021c48240098002000c00288e100ba001c20f847b120a351c00481b906f625f40178dff09260404351802c8027351c000800700ce110a002c00108f624146a38b83182a00143088dfe801f000c42f8f150065003642f820d160215dc2358ea4801303ec37883fd0d51000e0038001083e060c3b581bf00060dac0048007083e060c3b5800108f624145b68d47004600344c6898f12222d9c51f8ec310022e4420785210cb612a430d8e2e8007241400080090406000a004c183025a000448280030cca054c32f800906d6001c20f81830ed6351c00084d308f624145b6800d131a22bc4a58477147e3b0c5c8854f02e2136c18a869b0142171a006cd47000211ec0c18007083e0dac3b5890516da002e0278a3f1d862e442cf40099a8e0004269847b000a26344c98911115e252c4198099000e000420f876b0ffe11ec51f8599063a351c269890516da008c00486070af611f42cf854f001612dc6cd80a90f9205c421d85948017153c479873514be3a040fe830e801316643328233103e06e43be87c9182100166a3800109a6) (q (ReplayFast.packedGroup 3 0x2db45268b91147e138c290859f1216013c4c6898f130e264c4328b6711ce20cc727841907aa00343218607002a04d40e5400d8cca000423d8007083e0b5c0018b6d1a8e00343b2878d19b238f432d87a7025612a401d80cd00b500365958f6d04a6012a005c00306d6001c20f800108f624145b68d470db62ed43b2800f0cbe15e4006891b1706002a007c0010d690016003841f000211ec4828b6d1a8e000c3598005081a136417d8847103622bc45d832111c22e0c5888c15140e28fc5cd8df100131cd40a28980800b0b64003841f1a8e0004269847b120a003c02e84bd01860b5c00288e112ce393c0838419147e) (ReplayFast.packedGroup 2 0x12d0fae24140008005069e0174008800308f60d2c0dc8c0900160b62002c00d000a0dac003841f000211ec4828b6d1a8e000c359840d09b2211c40d88af117608841ed88e117062c4460a8a07172228fc004400d800211ec6a384d3000a0b640058013000e12f4041841f00ba0b5c48280c306d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444370 : (runProg 6 (evenMask 217) (s2444370,get4 s2444370 0) p2444370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h42 h44 h50 h52 h58 h59 h61 h63 h64 h122 h127 h188 h191
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2444370 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z924,Z3980,Z924,Z924⟩,(R Z1582 u127 127),Z2332⟩,⟨⟨Z368,Z3477,Z368,Z368⟩,⟨(R u6 Z1067 6),Z4072,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1773,Z2474⟩,⟨⟨Z575,Z3661,Z575,Z575⟩,(R u57 Z1226 57),(R u6 Z1921 6),Z2700⟩,⟨⟨(R u71 Z727 71),Z3861,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1450 u61 61),(R u57 Z2076 57),Z2829⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3320,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,(R Z4009 u60 60),Z952,Z952⟩,Z1621,Z2358⟩,⟨⟨(R u42 Z431 42),Z3522,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨Z1105,Z4094,Z1105,Z1105⟩,Z1800,(R Z2511 u50 50)⟩,⟨⟨Z612,Z3722,Z612,Z612⟩,Z1328,(R u7 Z1965 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z766,Z3908,Z766,Z766⟩,Z1487,(R Z2192 u44 44),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨Z188,Z3376,Z188,Z188⟩,⟨Z994,(R Z4029 u60 60),Z994,Z994⟩,(R u1 Z1655 1),(R u63 Z2392 63)⟩,⟨⟨Z493,Z3579,Z493,Z493⟩,⟨(R u71 Z1150 71),(R Z4125 u50 50),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1844,(R Z2620 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3763,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1378,(R u71 Z2003 71),Z2783⟩,⟨⟨(R u1 Z802 1),Z3931,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,Z2256,Z2909⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3432,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,Z4053,Z1032,Z1032⟩,(R Z1741 u106 106),(R Z2433 u127 127)⟩,⟨⟨Z526,Z3615,Z526,Z526⟩,⟨Z1193,Z4145,Z1193,Z1193⟩,Z1883,Z2680⟩,⟨⟨(R u7 Z688 7),Z3823,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,Z2040,Z2804⟩,⟨⟨Z875,Z3954,Z875,Z875⟩,(R u63 Z1544 63),(R Z2297 u61 61),(R u122 Z3092 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3305,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z3985,Z929,Z929⟩,(R Z1586 u127 127),(R u42 Z2336 42)⟩,⟨⟨(R u1 Z379 1),Z3495,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4077,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1778,Z2479⟩,⟨⟨Z579,Z3689,Z579,Z579⟩,Z1269,(R u70 Z1935 70),Z2706⟩,⟨⟨Z735,Z3874,Z735,Z735⟩,Z1457,(R u57 Z2083 57),Z2838⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3328,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z4016,Z972,Z972⟩,Z1629,Z2369⟩,⟨⟨(R u42 Z440 42),Z3550,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u7 Z1120 7),Z4098,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1823 u44 44) u52 52),(R u122 Z2582 122)⟩,⟨⟨Z619,Z3737,Z619,Z619⟩,(R Z1346 u59 59),(R u7 Z1974 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z775,Z3913,Z775,Z775⟩,Z1492,(R Z2196 u59 59),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3384,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z4035,Z1000,Z1000⟩,(R u65 Z1673 65),(R u63 Z2398 63)⟩,⟨⟨Z503,Z3585,Z503,Z503⟩,⟨(R u71 Z1156 71),(R Z4129 u60 60),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1850,Z2639⟩,⟨⟨(R u70 Z661 70),Z3786,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1386,Z2016,Z2787⟩,⟨⟨(R u1 Z809 1),Z3935,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1522,Z2266,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3437,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z4058,Z1039,Z1039⟩,(R Z1745 u106 106),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z548,Z3632,Z548,Z548⟩,⟨Z1200,(R (R Z4150 u50 50) u60 60),Z1200,Z1200⟩,Z1890,Z2684⟩,⟨⟨(R u7 Z697 7),Z3828,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,Z2048,(R u63 Z2808 63)⟩,⟨⟨Z895,Z3961,Z895,Z895⟩,(R u63 Z1549 63),(R Z2302 u61 61),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3309,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z3995,Z937,Z937⟩,Z1593,(R u42 Z2341 42)⟩,⟨⟨(R u1 Z386 1),Z3508,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1091 70),Z4084,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1786,Z2485⟩,⟨⟨Z599,Z3710,Z599,Z599⟩,Z1281,(R u70 Z1944 70),(R Z2721 u61 61)⟩,⟨⟨Z749,Z3878,Z749,Z749⟩,(R (R Z1477 u89 89) u125 125),(R (R (R u42 Z2140 42) u44 44) u58 58),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3337,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z978,Z4020,Z978,Z978⟩,Z1636,(R Z2380 u106 106)⟩,⟨⟨(R Z473 u106 106),Z3568,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u7 Z1127 7),Z4105,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1827,(R Z2590 u113 113)⟩,⟨⟨(R Z628 u69 69),Z3754,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1988 71),Z2761⟩,⟨⟨Z784,Z3920,Z784,Z784⟩,Z1497,Z2214,Z2892⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3390,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,(R Z4041 u50 50),Z1004,Z1004⟩,(R u42 Z1695 42),Z2409⟩,⟨⟨Z510,Z3593,Z510,Z510⟩,⟨Z1172,Z4135,Z1172,Z1172⟩,Z1860,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3792,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1400 u60 60),Z2023,Z2792⟩,⟨⟨(R u65 Z824 65),Z3945,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1532,(R Z2271 u106 106),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3445,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,Z4063,Z1048,Z1048⟩,Z1751,Z2462⟩,⟨⟨(R Z553 u44 44),Z3644,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1210,(R Z4155 u60 60),Z1210,Z1210⟩,(R Z1901 u69 69),Z2688⟩,⟨⟨(R u7 Z704 7),Z3832,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1420,Z2059,(R u63 Z2815 63)⟩,⟨⟨Z900,(R Z3966 u50 50),Z900,Z900⟩,Z1555,Z2317,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3314 u127 127),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z947,Z4000,Z947,Z947⟩,(R Z1613 u64 64),(R u42 Z2346 42)⟩,⟨⟨(R u65 Z405 65),Z3515,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),Z4088,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1796,(R u57 Z2502 57)⟩,⟨⟨(R Z606 u5 5),Z3716,(R Z606 u5 5),(R Z606 u5 5)⟩,(R Z1294 u58 58),(R u70 Z1950 70),Z2729⟩,⟨⟨Z758,Z3904,Z758,Z758⟩,Z1481,Z2170,(R Z2858 u127 127)⟩⟩,⟨⟨⟨Z161,Z3353,Z161,Z161⟩,⟨Z986,(R Z4025 u50 50),Z986,Z986⟩,Z1640,(R u63 Z2385 63)⟩,⟨⟨Z480,Z3574,Z480,Z480⟩,⟨(R u71 Z1142 71),(R Z4110 u60 60),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1832,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z641 6),Z3759,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1997 71),(R Z2776 u50 50)⟩,⟨⟨Z790,(R Z3925 u50 50),Z790,Z790⟩,Z1509,(R Z2221 u123 123),Z2904⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3417,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1022,Z4048,Z1022,Z1022⟩,Z1720,Z2415⟩,⟨⟨Z519,Z3608,Z519,Z519⟩,⟨Z1184,Z4141,Z1184,Z1184⟩,(R Z1875 u5 5),Z2676⟩,⟨⟨(R u70 Z677 70),Z3806,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1405,Z2034,Z2797⟩,⟨⟨Z847,Z3949,Z847,Z847⟩,(R u63 Z1538 63),Z2278,(R u122 (R Z2998 u106 106) 122)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3469,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),Z4068,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1763,Z2469⟩,⟨⟨Z567,Z3653,Z567,Z567⟩,⟨Z1215,Z4160,Z1215,Z1215⟩,(R u6 Z1914 6),Z2692⟩,⟨⟨(R u71 Z720 71),Z3839,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1425,(R u57 (R u42 Z2067 42) 57),(R u63 Z2820 63)⟩,⟨⟨Z913,Z3972,Z913,Z913⟩,Z1565,(R (R Z2327 u105 105) u125 125),(R u122 Z3201 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z925,Z3981,Z925,Z925⟩,(R Z1583 u127 127),Z2333⟩,⟨⟨(R u1 Z370 1),Z3488,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4073,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1774,Z2475⟩,⟨⟨Z576,Z3663,Z576,Z576⟩,(R u57 Z1229 57),(R u6 Z1923 6),Z2701⟩,⟨⟨(R u71 Z729 71),Z3866,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1451 u61 61),(R u57 Z2078 57),Z2833⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3321,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z956,(R Z4010 u60 60),Z956,Z956⟩,Z1624,Z2359⟩,⟨⟨Z433,Z3524,Z433,Z433⟩,⟨Z1110,(R Z4095 u50 50),Z1110,Z1110⟩,Z1803,(R u122 Z2578 122)⟩,⟨⟨Z613,Z3724,Z613,Z613⟩,Z1334,(R u7 Z1967 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z769,Z3909,Z769,Z769⟩,Z1488,(R (R Z2193 u44 44) u59 59),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z189,Z3378,Z189,Z189⟩,⟨Z996,Z4030,Z996,Z996⟩,(R u1 Z1656 1),(R u63 Z2394 63)⟩,⟨⟨Z495,Z3581,Z495,Z495⟩,⟨(R u71 Z1152 71),Z4126,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1846,Z2626⟩,⟨⟨(R u6 Z650 6),Z3767,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1380,(R u71 Z2004 71),Z2784⟩,⟨⟨(R u1 Z804 1),Z3932,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,Z2257,Z2910⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3433,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z4055,Z1034,Z1034⟩,Z1742,(R Z2434 u127 127)⟩,⟨⟨Z527,Z3616,Z527,Z527⟩,⟨Z1194,(R Z4147 u50 50),Z1194,Z1194⟩,Z1884,Z2681⟩,⟨⟨(R u7 Z691 7),Z3824,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1410,Z2042,Z2805⟩,⟨⟨Z878,Z3956,Z878,Z878⟩,Z1545,(R Z2299 u61 61),(R u122 Z3093 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3306,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z3986,Z931,Z931⟩,Z1587,Z2337⟩,⟨⟨(R u1 Z382 1),Z3498,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1077 6),Z4080,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1780,Z2482⟩,⟨⟨Z580,Z3696,Z580,Z580⟩,Z1270,(R u70 Z1938 70),Z2707⟩,⟨⟨Z739,Z3875,Z739,Z739⟩,Z1462,(R u42 Z2124 42),Z2839⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3331,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z973 u52 52),Z4017,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1630,Z2371⟩,⟨⟨Z442,Z3563,Z442,Z442⟩,⟨(R u7 Z1122 7),(R Z4099 u60 60),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1824 u44 44) u52 52),Z2583⟩,⟨⟨Z622,Z3739,Z622,Z622⟩,(R Z1348 u59 59),(R u7 Z1976 7),Z2753⟩,⟨⟨Z777,Z3914,Z777,Z777⟩,Z1493,Z2201,Z2887⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3385,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1001,Z4036,Z1001,Z1001⟩,(R u65 Z1679 65),(R u63 Z2399 63)⟩,⟨⟨Z504,Z3586,Z504,Z504⟩,⟨Z1158,Z4130,Z1158,Z1158⟩,Z1851,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3787,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1387,Z2017,Z2788⟩,⟨⟨(R u1 Z811 1),Z3939,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1523,Z2267,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3439,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z4059,Z1041,Z1041⟩,Z1746,(R Z2459 u64 64)⟩,⟨⟨(R Z550 u44 44),Z3633,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1202,(R Z4151 u50 50),Z1202,Z1202⟩,Z1892,Z2685⟩,⟨⟨(R u7 Z700 7),Z3829,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,Z2049,(R u63 Z2811 63)⟩,⟨⟨Z896,Z3963,Z896,Z896⟩,(R u63 Z1550 63),Z2304,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3310,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z939,Z3996,Z939,Z939⟩,Z1595,(R u42 Z2342 42)⟩,⟨⟨Z391,Z3509,Z391,Z391⟩,⟨(R u70 Z1093 70),Z4085,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1789,Z2486⟩,⟨⟨(R Z601 u5 5),Z3712,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1291 u58 58),(R u70 Z1946 70),(R Z2722 u61 61)⟩,⟨⟨Z751,Z3879,Z751,Z751⟩,(R Z1478 u125 125),(R (R (R u42 Z2141 42) u44 44) u58 58),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3339,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z979,Z4022,Z979,Z979⟩,Z1637,(R Z2381 u106 106)⟩,⟨⟨Z474,Z3569,Z474,Z474⟩,⟨(R u7 Z1129 7),(R Z4106 u50 50),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1828,Z2594⟩,⟨⟨Z633,Z3756,Z633,Z633⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1991 71),Z2762⟩,⟨⟨Z786,Z3921,Z786,Z786⟩,Z1499,(R (R Z2217 u105 105) u123 123),Z2893⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3408,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1009,Z4043,Z1009,Z1009⟩,(R u42 Z1698 42),Z2410⟩,⟨⟨Z512,Z3595,Z512,Z512⟩,⟨Z1176,(R Z4137 u60 60),Z1176,Z1176⟩,Z1866,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3801,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1402,Z2025,Z2793⟩,⟨⟨(R u65 Z830 65),Z3946,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1533,(R Z2273 u106 106),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3446,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z4064,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1752,Z2463⟩,⟨⟨Z558,Z3645,Z558,Z558⟩,⟨Z1212,Z4156,Z1212,Z1212⟩,(R Z1902 u69 69),Z2689⟩,⟨⟨(R u7 Z706 7),Z3833,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1421,Z2060,(R u63 Z2817 63)⟩,⟨⟨Z902,Z3967,Z902,Z902⟩,Z1561,(R (R Z2323 u105 105) u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3317,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z949,(R Z4001 u50 50),Z949,Z949⟩,Z1615,(R u42 Z2348 42)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3517,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1100 70),Z4090,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1797,(R u57 Z2503 57)⟩,⟨⟨Z607,Z3718,Z607,Z607⟩,(R Z1295 u58 58),(R u70 Z1951 70),Z2730⟩,⟨⟨Z760,Z3905,Z760,Z760⟩,Z1482,Z2181,Z2859⟩⟩,⟨⟨⟨Z162,Z3372,Z162,Z162⟩,⟨Z988,Z4026,Z988,Z988⟩,(R u1 Z1644 1),(R u63 Z2388 63)⟩,⟨⟨Z481,Z3575,Z481,Z481⟩,⟨(R u71 Z1144 71),Z4111,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1834,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z642 6),Z3760,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1375,(R u71 Z1999 71),(R Z2779 u50 50)⟩,⟨⟨Z792,(R Z3926 u50 50),Z792,Z792⟩,Z1510,(R (R Z2222 u105 105) u123 123),Z2906⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3424,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),Z4049,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1722,Z2419⟩,⟨⟨Z521,Z3610,Z521,Z521⟩,⟨Z1187,Z4142,Z1187,Z1187⟩,Z1879,Z2677⟩,⟨⟨(R u70 Z679 70),Z3811,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1406,Z2035,Z2800⟩,⟨⟨Z856,Z3950,Z856,Z856⟩,Z1540,Z2280,(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3470,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4069,Z1057,Z1057⟩,Z1768,Z2470⟩,⟨⟨Z569,Z3654,Z569,Z569⟩,⟨(R u57 Z1220 57),(R Z4162 u60 60),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1915 6),Z2693⟩,⟨⟨(R u71 Z721 71),Z3840,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1427,(R u57 (R u42 Z2070 42) 57),(R u63 Z2821 63)⟩,⟨⟨Z916,(R Z3973 u60 60),Z916,Z916⟩,Z1566,(R (R Z2328 u105 105) u125 125),(R Z3208 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z3983,Z926,Z926⟩,(R Z1584 u127 127),(R u42 Z2334 42)⟩,⟨⟨(R u1 Z373 1),Z3489,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),(R Z4074 u60 60),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1775,Z2476⟩,⟨⟨Z577,Z3666,Z577,Z577⟩,(R u57 Z1231 57),(R u6 Z1924 6),Z2703⟩,⟨⟨(R u71 Z730 71),Z3868,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1453 u61 61),(R u57 Z2080 57),Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3323,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z962,Z4011,Z962,Z962⟩,Z1625,Z2363⟩,⟨⟨(R u42 Z434 42),Z3545,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u7 Z1116 7),Z4096,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1806,Z2579⟩,⟨⟨Z616,Z3733,Z616,Z616⟩,(R Z1344 u59 59),(R u7 Z1968 7),(R Z2750 u125 125)⟩,⟨⟨Z771,Z3910,Z771,Z771⟩,Z1490,(R (R Z2194 u44 44) u59 59),(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z190,Z3380,Z190,Z190⟩,⟨Z998,Z4032,Z998,Z998⟩,(R u1 Z1659 1),Z2395⟩,⟨⟨Z496,Z3582,Z496,Z496⟩,⟨(R u71 Z1153 71),Z4127,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1848,Z2627⟩,⟨⟨(R u6 Z651 6),Z3773,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1381,Z2005,Z2785⟩,⟨⟨(R u1 Z806 1),(R Z3933 u60 60),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1518,Z2258,Z2911⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3434,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,(R Z4056 u50 50),Z1035,Z1035⟩,(R Z1743 u106 106),Z2435⟩,⟨⟨Z528,Z3619,Z528,Z528⟩,⟨Z1196,(R Z4148 u50 50),Z1196,Z1196⟩,Z1886,Z2682⟩,⟨⟨(R u7 Z694 7),Z3825,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,Z2043,Z2806⟩,⟨⟨Z884,Z3959,Z884,Z884⟩,Z1546,(R Z2300 u61 61),(R u122 Z3094 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3307,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z3989,Z933,Z933⟩,Z1590,Z2339⟩,⟨⟨(R u1 Z383 1),Z3501,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),Z4082,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1783,Z2483⟩,⟨⟨Z590,Z3707,Z590,Z590⟩,Z1274,(R u70 Z1940 70),Z2712⟩,⟨⟨Z743,Z3876,Z743,Z743⟩,Z1468,(R u42 Z2135 42),Z2844⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3333,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z976 u52 52),Z4018,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1634,(R Z2376 u106 106)⟩,⟨⟨Z448,Z3564,Z448,Z448⟩,⟨(R u7 Z1124 7),Z4100,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1825 u44 44) u52 52),(R u122 Z2584 122)⟩,⟨⟨Z625,Z3749,Z625,Z625⟩,Z1356,(R u7 Z1977 7),Z2755⟩,⟨⟨Z778,Z3916,Z778,Z778⟩,Z1494,Z2203,Z2888⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3386,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1002,Z4039,Z1002,Z1002⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2401 63)⟩,⟨⟨Z506,Z3589,Z506,Z506⟩,⟨Z1163,Z4132,Z1163,Z1163⟩,Z1852,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3789,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1389,Z2019,Z2790⟩,⟨⟨Z814,Z3943,Z814,Z814⟩,Z1529,Z2268,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3441,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,(R Z4060 u60 60),Z1043,Z1043⟩,Z1748,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z551 u44 44),Z3641,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1204,Z4153,Z1204,Z1204⟩,Z1895,Z2686⟩,⟨⟨(R u7 Z701 7),Z3830,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1418,Z2051,Z2812⟩,⟨⟨Z897,Z3964,Z897,Z897⟩,(R u63 Z1552 63),Z2306,(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3311 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z942,Z3997,Z942,Z942⟩,(R Z1609 u64 64),Z2343⟩,⟨⟨(R u65 Z396 65),Z3510,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z4086,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1794,Z2487⟩,⟨⟨(R Z602 u5 5),Z3713,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1292 u58 58),(R u70 Z1947 70),(R Z2724 u61 61)⟩,⟨⟨Z752,Z3881,Z752,Z752⟩,(R (R Z1479 u89 89) u125 125),(R (R u42 Z2142 42) u58 58),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3341,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,Z4023,Z982,Z982⟩,Z1638,Z2382⟩,⟨⟨Z477,Z3570,Z477,Z477⟩,⟨(R u7 Z1130 7),Z4107,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1829,Z2606⟩,⟨⟨(R u6 Z635 6),Z3757,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z1993 71),Z2767⟩,⟨⟨Z787,Z3923,Z787,Z787⟩,Z1500,(R (R Z2219 u105 105) u123 123),Z2895⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3410,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1013,(R Z4045 u60 60),Z1013,Z1013⟩,(R u42 Z1704 42),Z2412⟩,⟨⟨Z513,Z3596,Z513,Z513⟩,⟨Z1178,Z4138,Z1178,Z1178⟩,Z1869,Z2674⟩,⟨⟨(R u70 Z674 70),Z3803,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1403,Z2028,Z2794⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3947,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1534,(R Z2275 u106 106),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3452,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z4065,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1754,Z2465⟩,⟨⟨Z560,Z3651,Z560,Z560⟩,⟨Z1213,Z4158,Z1213,Z1213⟩,Z1905,Z2690⟩,⟨⟨(R u71 Z714 71),Z3835,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1423,Z2061,Z2818⟩,⟨⟨Z905,Z3968,Z905,Z905⟩,Z1562,(R Z2324 u105 105),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3318,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z950,(R Z4002 u50 50),Z950,Z950⟩,Z1616,Z2353⟩,⟨⟨Z421,Z3519,Z421,Z421⟩,⟨(R u70 Z1102 70),Z4092,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1798,(R u57 Z2505 57)⟩,⟨⟨Z609,Z3719,Z609,Z609⟩,Z1322,Z1952,Z2736⟩,⟨⟨Z761,Z3906,Z761,Z761⟩,Z1485,Z2183,Z2862⟩⟩,⟨⟨⟨Z164,Z3373,Z164,Z164⟩,⟨Z991,Z4027,Z991,Z991⟩,(R u1 Z1647 1),Z2389⟩,⟨⟨Z484,Z3577,Z484,Z484⟩,⟨(R u71 Z1146 71),Z4123,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1837,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z644 6),Z3761,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1376,(R u71 Z2000 71),Z2780⟩,⟨⟨(R u1 Z795 1),Z3927,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,Z2254,Z2907⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3425,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1027 u5 5),Z4050,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1725,Z2421⟩,⟨⟨Z522,Z3613,Z522,Z522⟩,⟨Z1189,Z4143,Z1189,Z1189⟩,Z1880,Z2678⟩,⟨⟨Z682,Z3816,Z682,Z682⟩,Z1407,Z2038,Z2801⟩,⟨⟨(R Z868 u50 50),Z3952,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u63 Z1541 63),Z2287,(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3471,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),(R Z4070 u50 50),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1769,Z2472⟩,⟨⟨Z570,Z3656,Z570,Z570⟩,⟨(R u57 Z1223 57),Z4163,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1918 6),Z2696⟩,⟨⟨(R u71 Z723 71),Z3841,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R u57 (R u42 Z2072 42) 57),(R u63 Z2823 63)⟩,⟨⟨Z919,(R Z3974 u60 60),Z919,Z919⟩,Z1571,Z2329,(R u63 Z3231 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z3984,Z928,Z928⟩,(R Z1585 u127 127),(R u42 Z2335 42)⟩,⟨⟨(R u1 Z376 1),Z3491,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),Z4075,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1777,Z2477⟩,⟨⟨Z578,Z3670,Z578,Z578⟩,(R u57 Z1232 57),(R u6 Z1925 6),Z2704⟩,⟨⟨(R u71 Z732 71),Z3873,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1454 u61 61),(R u57 Z2081 57),Z2836⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3327,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z965,Z4015,Z965,Z965⟩,Z1627,Z2365⟩,⟨⟨(R u42 Z437 42),Z3546,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u7 Z1118 7),Z4097,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1820 u44 44) u52 52),(R u122 Z2581 122)⟩,⟨⟨Z618,Z3735,Z618,Z618⟩,(R Z1345 u59 59),(R u7 Z1973 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z772,Z3912,Z772,Z772⟩,Z1491,(R (R Z2195 u44 44) u59 59),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3382,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,Z4034,Z999,Z999⟩,(R u65 Z1670 65),(R u63 Z2396 63)⟩,⟨⟨Z501,Z3583,Z501,Z501⟩,⟨(R u71 Z1155 71),Z4128,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1849,Z2630⟩,⟨⟨Z656,Z3784,Z656,Z656⟩,Z1383,Z2011,Z2786⟩,⟨⟨(R u1 Z808 1),(R Z3934 u60 60),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1519,Z2259,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3436,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z4057,Z1037,Z1037⟩,(R Z1744 u106 106),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z530,Z3620,Z530,Z530⟩,⟨Z1198,(R Z4149 u50 50),Z1198,Z1198⟩,Z1889,Z2683⟩,⟨⟨(R u7 Z695 7),Z3827,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1414,Z2045,Z2807⟩,⟨⟨Z892,Z3960,Z892,Z892⟩,(R u63 Z1547 63),(R Z2301 u61 61),Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z3991,Z935,Z935⟩,Z1592,(R u42 Z2340 42)⟩,⟨⟨(R u1 Z385 1),Z3505,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1089 70),(R Z4083 u50 50),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1784,Z2484⟩,⟨⟨Z596,Z3708,Z596,Z596⟩,Z1275,(R u70 Z1941 70),Z2713⟩,⟨⟨Z746,Z3877,Z746,Z746⟩,(R (R Z1476 u89 89) u125 125),(R (R (R u42 Z2138 42) u44 44) u58 58),Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3335,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z977 u52 52),Z4019,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1635,(R Z2378 u106 106)⟩,⟨⟨(R Z472 u106 106),Z3566,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u7 Z1126 7),Z4103,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1826,Z2586⟩,⟨⟨(R Z627 u69 69),Z3752,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1365,(R u7 Z1978 7),Z2756⟩,⟨⟨Z781,Z3919,Z781,Z781⟩,Z1496,Z2205,Z2889⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3388,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,Z4040,Z1003,Z1003⟩,Z1693,Z2404⟩,⟨⟨Z507,Z3591,Z507,Z507⟩,⟨Z1170,(R Z4133 u50 50),Z1170,Z1170⟩,Z1857,(R Z2643 u113 113)⟩,⟨⟨(R u70 Z668 70),Z3791,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1392,Z2022,Z2791⟩,⟨⟨(R u65 Z821 65),Z3944,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1530,Z2269,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3443,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z4061,Z1045,Z1045⟩,Z1749,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3642,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1207,Z4154,Z1207,Z1207⟩,(R Z1900 u69 69),Z2687⟩,⟨⟨(R u7 Z703 7),Z3831,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1419,Z2054,(R u63 Z2814 63)⟩,⟨⟨Z898,(R Z3965 u50 50),Z898,Z898⟩,(R u63 Z1553 63),Z2311,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3313 u127 127),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z945,Z3999,Z945,Z945⟩,(R Z1610 u64 64),Z2345⟩,⟨⟨(R u65 Z399 65),Z3512,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),(R Z4087 u60 60),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1795,(R u57 Z2499 57)⟩,⟨⟨(R Z604 u5 5),Z3715,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1293 u58 58),(R u70 Z1949 70),(R Z2726 u61 61)⟩,⟨⟨Z755,Z3903,Z755,Z755⟩,(R (R Z1480 u89 89) u125 125),(R (R (R u42 Z2143 42) u44 44) u58 58),(R Z2857 u127 127)⟩⟩,⟨⟨⟨Z141,Z3352,Z141,Z141⟩,⟨Z983,Z4024,Z983,Z983⟩,Z1639,Z2383⟩,⟨⟨Z478,Z3572,Z478,Z478⟩,⟨(R u71 Z1139 71),Z4109,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1830,Z2607⟩,⟨⟨(R u6 Z638 6),Z3758,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1373 u123 123),(R u71 Z1994 71),Z2768⟩,⟨⟨Z789,Z3924,Z789,Z789⟩,Z1508,(R (R Z2220 u105 105) u123 123),Z2902⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3413,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1019,Z4046,Z1019,Z1019⟩,(R Z1716 u50 50),Z2413⟩,⟨⟨Z516,Z3606,Z516,Z516⟩,⟨Z1181,(R Z4140 u50 50),Z1181,Z1181⟩,(R Z1874 u5 5),Z2675⟩,⟨⟨(R u70 Z676 70),Z3805,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1404,Z2033,Z2796⟩,⟨⟨Z845,Z3948,Z845,Z845⟩,Z1535,Z2276,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3456,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1054 u69 69),Z4067,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1760,Z2468⟩,⟨⟨Z561,Z3652,Z561,Z561⟩,⟨Z1214,(R Z4159 u60 60),Z1214,Z1214⟩,(R u6 Z1909 6),Z2691⟩,⟨⟨(R u71 Z717 71),Z3837,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1424,Z2062,Z2819⟩,⟨⟨Z907,Z3971,Z907,Z907⟩,Z1563,(R (R Z2325 u105 105) u125 125),(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3319,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z4007,Z951,Z951⟩,Z1618,Z2357⟩,⟨⟨(R u42 Z425 42),Z3521,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1103 70),Z4093,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1799,(R u57 Z2506 57)⟩,⟨⟨Z610,Z3721,Z610,Z610⟩,Z1327,Z1958,Z2742⟩,⟨⟨Z763,Z3907,Z763,Z763⟩,Z1486,(R (R Z2191 u44 44) u59 59),Z2863⟩⟩,⟨⟨⟨Z187,Z3375,Z187,Z187⟩,⟨Z992,Z4028,Z992,Z992⟩,(R u1 Z1650 1),(R u63 Z2390 63)⟩,⟨⟨Z490,Z3578,Z490,Z490⟩,⟨(R u71 Z1148 71),Z4124,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1839,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3762,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1377,(R u71 Z2002 71),Z2782⟩,⟨⟨(R u1 Z798 1),Z3928,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,Z2255,Z2908⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3427,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1028 u5 5),Z4051,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1731,(R Z2432 u127 127)⟩,⟨⟨Z525,Z3614,Z525,Z525⟩,⟨Z1191,(R Z4144 u60 60),Z1191,Z1191⟩,Z1881,Z2679⟩,⟨⟨Z686,Z3817,Z686,Z686⟩,Z1408,Z2039,Z2803⟩,⟨⟨Z872,Z3953,Z872,Z872⟩,(R u63 Z1543 63),Z2291,(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3472,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4071,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1772,Z2473⟩,⟨⟨Z574,Z3658,Z574,Z574⟩,⟨(R u57 Z1225 57),(R Z4165 u60 60),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1920 6),Z2698⟩,⟨⟨(R u71 Z726 71),Z3854,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1430,(R u57 (R u42 Z2074 42) 57),(R u63 Z2824 63)⟩,⟨⟨Z921,Z3979,Z921,Z921⟩,Z1572,(R u42 Z2330 42),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444370 ok2444370)
