import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2464014 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 1917034) (lf 548883) (lf 548883)) (lf 11363464596172608782356) (lf 1135030266232406172) (lf 140754468831420)) (node (lf 7969822190145161576584) (lf 103916399665325) (lf 130857454854342) (lf 3162391)) (node (lf 55528357437477) (lf 128106595147973) (lf 68726792429645) (lf 3342673)) (node (lf 3020251173) (lf 53331750412361) (lf 9372022478413690945710) (lf 3539321))) (node (node (node (lf 385055) (lf 131956428636256) (lf 385055) (lf 385055)) (lf 104465954029718) (lf 17114587295) (lf 140754603065534)) (node (lf 6241361941) (lf 1432213954964602910) (lf 132506789388489) (lf 3309861)) (node (lf 1368103) (lf 1486246156383649867) (lf 132507057823917) (lf 3162463)) (node (lf 15906218149) (lf 132506252353737) (lf 141303419347121) (lf 3506559))) (node (node (node (lf 3556941843) (lf 136355146301546) (lf 3556941843) (lf 3556941843)) (lf 136901614280857) (lf 9445746396616225063072) (lf 1157564758855909600)) (node (lf 2080595991) (lf 4899512387) (lf 61030211084331) (lf 3424565)) (node (lf 31339370061863) (lf 13758980293) (lf 69826572574823) (lf 3359079)) (node (lf 16040468655) (lf 136904298930377) (lf 25233924152) (lf 123156577386536))) (node (node (lf 1253401) (lf 105015911211163) (lf 130307766132901) (lf 3547567)) (node (lf 8191210140627843104918) (lf 56630151028807) (lf 130857655943338) (lf 3547567)) (node (lf 8560118009301034123400) (lf 7449731147) (lf 132507192058063) (lf 3441009)) (node (lf 131953275027628) (lf 1810525) (lf 8523833451) (lf 138550545711156)))) (node (node (node (node (lf 145140367032329) (lf 2080894) (lf 145140367032329) (lf 145140367032329)) (lf 103916265447589) (lf 6510338079) (lf 2089087)) (node (lf 1270031589472165906) (lf 139100906021021) (lf 130857387475110) (lf 3424537)) (node (lf 1315106069726691365) (lf 128107132035269) (lf 110016824868412175078228012) (lf 3473749)) (node (lf 4094042157) (lf 62128917192781) (lf 1657386792662171728) (lf 3375485))) (node (node (node (lf 1433759) (lf 126459138850916) (lf 1433759) (lf 1433759)) (lf 66524279119913) (lf 1585320401457348688) (lf 141304359002353)) (node (lf 12684861595) (lf 140200551866543) (lf 128108474212521) (lf 3326247)) (node (lf 11745435815) (lf 128656686547147) (lf 139104127590573) (lf 3440993)) (node (lf 3288719403) (lf 1080987069898670280) (lf 9445818464107210014896) (lf 102264782405656))) (node (node (node (lf 3557007381) (lf 138554572243056) (lf 3557007381) (lf 3557007381)) (lf 34638710399027) (lf 7181492323) (lf 3195139)) (node (lf 6375596055) (lf 55530505183301) (lf 109412288176133265261609002) (lf 3227961)) (node (lf 10920724719606218145828) (lf 14832771277) (lf 69826438324327) (lf 3506535)) (node (lf 12819226791) (lf 136354476007624) (lf 141303956185273) (lf 136350717116456))) (node (node (lf 88520954929301) (lf 103366643761306) (lf 129757943210148) (lf 3195149)) (node (lf 88521357631641) (lf 12027736546106405347394) (lf 62129722712141) (lf 3227975)) (node (lf 1342104577880981547) (lf 14027448523) (lf 140203773485287) (lf 3359091)) (node (lf 3557187603) (lf 68725987057741) (lf 2072701) (lf 123157785346106)))) (node (node (node (node (lf 368669) (lf 128656283091016) (lf 368669) (lf 368669)) (lf 103366241058964) (lf 8523603999) (lf 1720444884832075838)) (node (lf 102265185861787) (lf 1135011022429913260) (lf 128108608659625) (lf 3244315)) (node (lf 12148121765) (lf 8560262142083443769540) (lf 132507057873069) (lf 3408215)) (node (lf 7315365933) (lf 12396716473473078771788) (lf 132507192107241) (lf 3473789))) (node (node (node (lf 1543675923) (lf 138553766936676) (lf 1543675923) (lf 1543675923)) (lf 12416622761) (lf 1585320401323032608) (lf 141304358904033)) (node (lf 14832345237) (lf 1144019321196232862) (lf 136904835670185) (lf 3195179)) (node (lf 15503532199) (lf 7315497035) (lf 9298240007368015970476) (lf 3195235)) (node (lf 4228243499) (lf 22817767444) (lf 9445818463007429755056) (lf 126454038577176))) (node (node (node (lf 12080873621) (lf 139654889193596) (lf 12080873621) (lf 12080873621)) (lf 94905178124558541550665770) (lf 1876069) (lf 3260675)) (node (lf 12819112095) (lf 125907840344261) (lf 109412288176132714901618730) (lf 3522875)) (node (lf 128104447402121) (lf 15906611405) (lf 69826438291535) (lf 3457387)) (node (lf 1450033) (lf 14967087259) (lf 140754200363192) (lf 1474612))) (node (node (lf 88520954929289) (lf 33539064504349) (lf 1892455) (lf 3326221)) (node (lf 88521290514584) (lf 15436726471) (lf 59930565189677) (lf 3424585)) (node (lf 15772000427) (lf 13893198023) (lf 140203773485231) (lf 3506547)) (node (lf 31339638579237) (lf 12839492374438441746460) (lf 1711436586065559612) (lf 131953878499386)))) (node (node (node (node (lf 1417373) (lf 139651399532616) (lf 1417373) (lf 1417373)) (lf 12819161239) (lf 15101321375) (lf 141304358887647)) (node (lf 2214830101) (lf 1564735) (lf 136904835915977) (lf 3277089)) (node (lf 125905692598437) (lf 8560262142083443769480) (lf 139104127639757) (lf 3539287)) (node (lf 11879686309) (lf 132506252353743) (lf 132507192074417) (lf 3383707))) (node (node (node (lf 10109040946669330530323) (lf 136354877866086) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 16711622825) (lf 8302034753247350751392) (lf 141303956250849)) (node (lf 2214846491) (lf 5033746499) (lf 9150634525732254580904) (lf 3309873)) (node (lf 15503581351) (lf 6241755205) (lf 62129856929895) (lf 3391845)) (node (lf 7449600047) (lf 22952001606) (lf 203417839222834) (lf 98967321215016))) (node (node (lf 2080563219) (lf 94905178124557991190806554) (lf 1603340847750594596) (lf 3416479)) (node (lf 14966579355) (lf 125358017413317) (lf 131407411765419) (lf 3211583)) (node (lf 101716705222793) (lf 6376005711) (lf 140203907735787) (lf 3162479)) (node (lf 1369155862660497452) (lf 1827019) (lf 1153058409375531192) (lf 126455917625396))) (node (node (lf 119309428072601) (lf 68723570810925) (lf 1612345298024710182) (lf 3260687)) (node (lf 1400999) (lf 1477220814650114056) (lf 62129722662989) (lf 3244363)) (node (lf 129205167055019) (lf 16040714439) (lf 9372026984762366017710) (lf 3424633)) (node (lf 29140480991253) (lf 16980353229) (lf 141304224653501) (lf 1638472))))) (node (node (node (node (node (lf 17314627602) (lf 1966192) (lf 17314627602) (lf 17314627602)) (lf 11363446580124630417428) (lf 1826911) (lf 140754468700348)) (node (lf 7969822190145161560200) (lf 103916399665309) (lf 130857454854310) (lf 3211543)) (node (lf 55528894308389) (lf 119311039013063) (lf 68726792429613) (lf 3375445)) (node (lf 4094009387) (lf 62128917192783) (lf 1974385) (lf 3187075))) (node (node (node (lf 647199) (lf 136354475212896) (lf 647199) (lf 647199)) (lf 12752044182) (lf 1144037465621381278) (lf 140754602934462)) (node (lf 6241624093) (lf 12819325103) (lf 132506789388457) (lf 3162407)) (node (lf 56628003282983) (lf 13893214411) (lf 139104396091597) (lf 3318163)) (node (lf 15906349229) (lf 1008921229322191048) (lf 141303419314385) (lf 3539327))) (node (node (node (lf 29139004497941) (lf 138554169589866) (lf 29139004497941) (lf 29139004497941)) (lf 136901614182553) (lf 6913040483) (lf 1157563659344281824)) (node (lf 4228112411) (lf 5167947843) (lf 59930565173291) (lf 3473717)) (node (lf 31338833174537) (lf 14832738507) (lf 62129856897071) (lf 3408231)) (node (lf 11745452199) (lf 123709622395033) (lf 25233924152) (lf 126455112319016))) (node (node (lf 18143619768341) (lf 104466222637226) (lf 128108474179749) (lf 3383707)) (node (lf 1318945) (lf 6912811079) (lf 1941613) (lf 3391811)) (node (lf 1400875) (lf 6375989319) (lf 132507192058031) (lf 3457393)) (node (lf 131953275027624) (lf 6510321741) (lf 8523833403) (lf 139650057355316)))) (node (node (node (node (lf 110512261243017) (lf 123158724870216) (lf 110512261243017) (lf 110512261243017)) (lf 103366442524836) (lf 69825498701903) (lf 69827243663455)) (node (lf 10671595675) (lf 139100905971885) (lf 132506789404901) (lf 3490073)) (node (lf 11611218085) (lf 128107668906181) (lf 132507057873125) (lf 3490133)) (node (lf 7315267629) (lf 62128917192777) (lf 1657386792662171696) (lf 3391869))) (node (node (node (lf 1695903) (lf 128658162139236) (lf 1695903) (lf 1695903)) (lf 66524279119897) (lf 1585320401457348640) (lf 141304359002337)) (node (lf 10805813397) (lf 140200551866527) (lf 136905372803273) (lf 3408169)) (node (lf 1384615) (lf 1679437) (lf 9298240007368016167116) (lf 3490145)) (node (lf 3288719399) (lf 1080987069898653896) (lf 8892402629997261095088) (lf 1245208))) (node (node (node (lf 99516339658901) (lf 139654083887216) (lf 99516339658901) (lf 99516339658901)) (lf 34638710399019) (lf 6913024067) (lf 3219847)) (node (lf 6375858207) (lf 6778593349) (lf 109411845445267746617638954) (lf 3359035)) (node (lf 10920724719606218145800) (lf 15906513101) (lf 61030076833839) (lf 3359083)) (node (lf 16040452263) (lf 123159866572952) (lf 141303956054201) (lf 138549740404776))) (node (node (lf 84122774184073) (lf 104466155389082) (lf 127558718357668) (lf 3244301)) (node (lf 123705863954589) (lf 127007486189767) (lf 62129722712109) (lf 3342663)) (node (lf 1342130966160048171) (lf 14027448519) (lf 131407411994831) (lf 3391859)) (node (lf 3959840787) (lf 68725987057693) (lf 68726792364093) (lf 125356808634426)))) (node (node (node (node (lf 630813) (lf 131954818023496) (lf 630813) (lf 630813)) (lf 846777897163456660) (lf 12913288357932668928030) (lf 1720444884831944766)) (node (lf 1286173) (lf 1135011022429913244) (lf 136905372803303) (lf 3277083)) (node (lf 15369347237) (lf 7969930299079227113608) (lf 139104127639781) (lf 3424599)) (node (lf 11879686315) (lf 123709085573325) (lf 132507192107217) (lf 3506557))) (node (node (node (lf 1812111379) (lf 139653278580836) (lf 1812111379) (lf 1812111379)) (lf 12416622745) (lf 141302345490649) (lf 141304224751857)) (node (lf 14832607389) (lf 4765294659) (lf 9150666052579048063176) (lf 3309867)) (node (lf 1433767) (lf 5436448837) (lf 9298226494919463764140) (lf 3228003)) (node (lf 7449468971) (lf 22817570836) (lf 1007715) (lf 128653061865496))) (node (node (lf 1237015) (lf 94905178124558541550665754) (lf 59930162520101) (lf 3293443)) (node (lf 14966595743) (lf 13691846853) (lf 131407546245323) (lf 3277117)) (node (lf 128104984289445) (lf 8707854109071898132676) (lf 69826438291503) (lf 3178861)) (node (lf 62125695688745) (lf 1810635) (lf 140754200232120) (lf 109963242962996))) (node (node (lf 101715631349911) (lf 68723570860085) (lf 61029808365639) (lf 3162383)) (node (lf 123156108132508) (lf 1646665) (lf 68726792478797) (lf 3457353)) (node (lf 129205167038635) (lf 14966972619) (lf 140203773452495) (lf 3252619)) (node (lf 31339638579221) (lf 15101305037) (lf 14020088513050138345532) (lf 136351925076026)))) (node (node (node (node (lf 1679517) (lf 125359358771296) (lf 1679517) (lf 1679517)) (lf 12752191654) (lf 140202833862863) (lf 141304358887615)) (node (lf 4093911069) (lf 69823216705583) (lf 136904835915945) (lf 3178789)) (node (lf 125906229469349) (lf 8560262142083443753096) (lf 139104127639725) (lf 3178845)) (node (lf 12685025453) (lf 123709085556937) (lf 141303419347177) (lf 3408255))) (node (node (node (lf 1220629) (lf 138553901154406) (lf 1220629) (lf 1220629)) (lf 16711622809) (lf 9445746397716005191840) (lf 1157564759124410608)) (node (lf 2214846487) (lf 6644359235) (lf 9150666052579047833768) (lf 3277107)) (node (lf 1384489) (lf 7315497029) (lf 69826572574827) (lf 3424613)) (node (lf 11879702699) (lf 22952001558) (lf 2039929) (lf 102265856147496))) (node (node (lf 1252017190694215698) (lf 105016045559979) (lf 1603336999258325028) (lf 3449251)) (node (lf 12819095703) (lf 1630279) (lf 130857723322570) (lf 3277119)) (node (lf 6789194545579406164104) (lf 7449747535) (lf 132507192090831) (lf 3285391)) (node (lf 132503030849705) (lf 1826971) (lf 8523849851) (lf 128654940913716))) (node (node (lf 6789122479188201341064) (lf 68723570810909) (lf 1612349146650951718) (lf 3293455)) (node (lf 11409866916) (lf 1477224663142154248) (lf 62129722662957) (lf 3342667)) (node (lf 15772115115) (lf 16040845519) (lf 8855513644349823500462) (lf 3449251)) (node (lf 31339638464533) (lf 16980353181) (lf 141304224522429) (lf 1835104))))) (node (node (node (node (node (lf 40134926082057) (lf 2031736) (lf 40134926082057) (lf 40134926082057)) (lf 11363464594523139899412) (lf 6510338127) (lf 139104060407996)) (node (lf 1269787) (lf 139100906021045) (lf 127558852591782) (lf 3227927)) (node (lf 55528894341157) (lf 128107668906183) (lf 110016382146554406048989228) (lf 3391829)) (node (lf 7315234859) (lf 53331750395977) (lf 62129856946257) (lf 3219847))) (node (node (node (lf 647215) (lf 138553498501216) (lf 647215) (lf 647215)) (lf 1515577) (lf 1843297) (lf 140203706269886)) (node (lf 10805813403) (lf 12819325087) (lf 136904835899593) (lf 3211559)) (node (lf 161631296618535) (lf 15772262603) (lf 139104396091565) (lf 3375457)) (node (lf 8707709976289488486564) (lf 1080978823360118984) (lf 141303419314353) (lf 92369177608216))) (node (node (node (lf 1946361877) (lf 139653681234026) (lf 1946361877) (lf 1946361877)) (lf 1116994424494424216) (lf 7181475939) (lf 3162371)) (node (lf 6375596059) (lf 6778560579) (lf 61030076801067) (lf 3506485)) (node (lf 31339370061861) (lf 15906480331) (lf 69826572574799) (lf 3424615)) (node (lf 12819226795) (lf 136904298930329) (lf 25233924152) (lf 128654135607336))) (node (node (lf 10330428896601853558792) (lf 104466222637210) (lf 130307497435301) (lf 3178761)) (node (lf 53328528777241) (lf 6912794691) (lf 62129722712165) (lf 3178821)) (node (lf 58827831877675) (lf 7449731143) (lf 140203907735759) (lf 3482023)) (node (lf 131953275011240) (lf 8389402717) (lf 8255266875) (lf 1523770)))) (node (node (node (node (lf 11275534473) (lf 125357748158536) (lf 11275534473) (lf 11275534473)) (lf 103366442524820) (lf 69825498701855) (lf 69826438225983)) (node (lf 12550643867) (lf 139100905971869) (lf 136904835916005) (lf 3162395)) (node (lf 12148088997) (lf 128106595131529) (lf 139104396091627) (lf 3539285)) (node (lf 4094009381) (lf 12396644407632502292552) (lf 1657386792661942320) (lf 3416479))) (node (node (node (lf 1695919) (lf 131956697071716) (lf 1695919) (lf 1695919)) (lf 66524279021593) (lf 12986944728738600452128) (lf 141304358969585)) (node (lf 12684894365) (lf 17114325167) (lf 136905372803241) (lf 3457321)) (node (lf 15503532199) (lf 5167996997) (lf 9298240007368016167084) (lf 3514795)) (node (lf 4228259887) (lf 6241689621) (lf 9445818464107209818288) (lf 109961363914776))) (node (node (node (lf 10470228117) (lf 138555109113976) (lf 10470228117) (lf 10470228117)) (lf 33539064487979) (lf 7181459523) (lf 3227907)) (node (lf 10805829787) (lf 6778626117) (lf 109412288176133265261412394) (lf 3391803)) (node (lf 10920724719606218129416) (lf 14832738501) (lf 69826438324303) (lf 3391851)) (node (lf 16040583343) (lf 136354476007576) (lf 136904835801273) (lf 139649252048936))) (node (node (lf 101715094462613) (lf 1548349) (lf 129757741613220) (lf 3260685)) (node (lf 123705863954585) (lf 13826064583) (lf 68726792478821) (lf 3375433)) (node (lf 102816082665643) (lf 14966989007) (lf 131407411994799) (lf 3424627)) (node (lf 1378133375302656018) (lf 8389369933) (lf 1711436586065690716) (lf 126456320278586)))) (node (node (node (node (lf 630829) (lf 136352864600136) (lf 630829) (lf 630829)) (lf 12819308711) (lf 15101321423) (lf 1720444884026638398)) (node (lf 1946378261) (lf 1135011022429847708) (lf 132506789404873) (lf 3178785)) (node (lf 15369412773) (lf 8560226109437932765320) (lf 130307900350669) (lf 3473751)) (node (lf 12684992683) (lf 132505178595533) (lf 141303419363561) (lf 3539325))) (node (node (node (lf 1812127763) (lf 128658296356966) (lf 1812127763) (lf 1812127763)) (lf 16711622837) (lf 123709890961617) (lf 141304224751841)) (node (lf 8117414157133615939732) (lf 5033730115) (lf 9150666052579048063144) (lf 3178801)) (node (lf 15503581351) (lf 6241787981) (lf 9298240007367613317292) (lf 3309923)) (node (lf 4228243495) (lf 186923151294484) (lf 1007667) (lf 131951596797976))) (node (node (lf 1677910035) (lf 94905178124558541550600218) (lf 55531981545509) (lf 3326211)) (node (lf 10671579287) (lf 15302459589) (lf 131407546245291) (lf 3309885)) (node (lf 101716168319113) (lf 1695823) (lf 110620845065368920025317422) (lf 3309933)) (node (lf 62125695672361) (lf 1810587) (lf 136904768684216) (lf 123157382692916))) (node (node (lf 119307817394327) (lf 68723570860077) (lf 1612349146651181126) (lf 3211535)) (node (lf 1368229) (lf 44535120453701) (lf 68726792478765) (lf 3162443)) (node (lf 12550791339) (lf 16040714443) (lf 140203773452463) (lf 3375481)) (node (lf 33538661834789) (lf 16980386013) (lf 1711436585126035516) (lf 138550948364346)))) (node (node (node (node (lf 1679533) (lf 126458870415456) (lf 1679533) (lf 1679533)) (lf 12752191638) (lf 140202833862815) (lf 141304358756543)) (node (lf 6241394717) (lf 69823216705567) (lf 128108608430249) (lf 3195173)) (node (lf 125906229502117) (lf 1663051) (lf 139104396091621) (lf 3195229)) (node (lf 15906250925) (lf 132505178579145) (lf 132507057856721) (lf 3441023))) (node (node (node (lf 29138736029715) (lf 139653412798566) (lf 29138736029715) (lf 29138736029715)) (lf 101716973658265) (lf 9445746397716005126304) (lf 1157564759124410592)) (node (lf 4228128799) (lf 11880144576919061954627) (lf 9150666052578913616040) (lf 3375413)) (node (lf 26940786663461) (lf 7315628109) (lf 62129856929871) (lf 3457381)) (node (lf 11879702695) (lf 22951804950) (lf 3080313) (lf 1376296))) (node (node (lf 10671562903) (lf 105016045559963) (lf 1603340847750348836) (lf 3482023)) (node (lf 14966579351) (lf 4899528771) (lf 130857723322538) (lf 3309887)) (node (lf 8560081976655523119240) (lf 5302214727) (lf 132507192090799) (lf 3375473)) (node (lf 132503030833321) (lf 1663131) (lf 8389615723) (lf 131953475846196))) (node (node (lf 7969714099905612644488) (lf 11658617006051033448476) (lf 131407277777063) (lf 3326223)) (node (lf 1351717) (lf 1477224663142137864) (lf 68727060930637) (lf 3178833)) (node (lf 1053944579064430763) (lf 8781650092566125297862) (lf 9372026984762365821102) (lf 3473785)) (node (lf 33538661720085) (lf 139103322218701) (lf 139104127525053) (lf 1867876))))) (node (node (node (node (node (lf 145138219417609) (lf 2064508) (lf 145138219417609) (lf 145138219417609)) (lf 11363464596172608667668) (lf 8523620447) (lf 1153060608667254972)) (node (lf 32437673615379) (lf 139100906021037) (lf 1071984270166769830) (lf 3277079)) (node (lf 1315079681447624741) (lf 119311039013061) (lf 110016824881924623630434348) (lf 3424597)) (node (lf 3288703013) (lf 62127843418185) (lf 62129856946225) (lf 3342715))) (node (node (node (lf 148439304618014) (lf 139653010145376) (lf 148439304618014) (lf 148439304618014)) (lf 31339638497305) (lf 53332690051153) (lf 141304359002361)) (node (lf 10537361557) (lf 17114325179) (lf 136904835899561) (lf 3227943)) (node (lf 161635054764071) (lf 15772278987) (lf 139104127590605) (lf 3408225)) (node (lf 1433647) (lf 1080987069898670284) (lf 9445818464107210014928) (lf 98966247473176))) (node (node (node (lf 3556974613) (lf 136355548954736) (lf 3556974613) (lf 3556974613)) (lf 1531963) (lf 6778806339) (lf 3187075)) (node (lf 4228112407) (lf 5167980613) (lf 109412288176133265261609034) (lf 3522869)) (node (lf 31339370061833) (lf 14027432133) (lf 69826572574767) (lf 3457383)) (node (lf 16040452267) (lf 136903761928345) (lf 141303956185305) (lf 131952670539816))) (node (node (lf 10330428900450345582600) (lf 855787295844155546) (lf 129757943210180) (lf 3178765)) (node (lf 1297054836638056472) (lf 6912860231) (lf 68727060930667) (lf 3342661)) (node (lf 58827831894059) (lf 7449862223) (lf 140203907735727) (lf 3506545)) (node (lf 3959857203) (lf 6510321693) (lf 13946306041455445884986) (lf 109963645616186)))) (node (node (node (node (lf 13423149193) (lf 126457259802696) (lf 13423149193) (lf 13423149193)) (lf 101167217803412) (lf 8523604047) (lf 1720444884832075870)) (node (lf 12550660251) (lf 851282596235411612) (lf 128108608659657) (lf 3195163)) (node (lf 15369314469) (lf 128107668971721) (lf 132507057873101) (lf 3359063)) (node (lf 7315234853) (lf 12396716465226540220488) (lf 1657386792527724592) (lf 3441021))) (node (node (node (lf 13825851550) (lf 136354743648356) (lf 13825851550) (lf 13825851550)) (lf 1405189058262794264) (lf 1585320401457250336) (lf 141304358969569)) (node (lf 12684861589) (lf 17114325151) (lf 132506789159081) (lf 3162411)) (node (lf 11745435815) (lf 6241755211) (lf 8855504637150434525356) (lf 3162467)) (node (lf 3154468903) (lf 22817767492) (lf 9445818464106941382832) (lf 123155503644696))) (node (node (node (lf 12080840853) (lf 139654620758136) (lf 12080840853) (lf 12080840853)) (lf 34638576115755) (lf 13060772241828668530754) (lf 3252619)) (node (lf 10805829783) (lf 11953940561512800755778) (lf 109412288167125515646877738) (lf 3440955)) (node (lf 128105521160359) (lf 15906480325) (lf 69826438324271) (lf 3441003)) (node (lf 8781505959783715651750) (lf 136354006106264) (lf 140754200363224) (lf 102266661453876))) (node (node (lf 119307280507029) (lf 33539064504365) (lf 1062977070777794724) (lf 3293453)) (node (lf 123705863938201) (lf 15436677319) (lf 59930565189709) (lf 3408201)) (node (lf 12550774955) (lf 16040730831) (lf 140203773485263) (lf 3473779)) (node (lf 1482805) (lf 8389369885) (lf 1711436586065690684) (lf 128655343566906)))) (node (node (node (node (lf 147339658756124) (lf 138551887888456) (lf 147339658756124) (lf 147339658756124)) (lf 12416508055) (lf 17114603743) (lf 14093884496544365527102)) (node (lf 6241361947) (lf 1135011022027194524) (lf 132506789404841) (lf 3211553)) (node (lf 99517413531813) (lf 8560262138234951729288) (lf 130307900350637) (lf 3490135)) (node (lf 15906218155) (lf 123709085573321) (lf 132507192074449) (lf 3359103))) (node (node (node (lf 3422740499) (lf 131956831289446) (lf 3422740499) (lf 3422740499)) (lf 12416524441) (lf 9445746397716005191888) (lf 141304224686305)) (node (lf 1302559) (lf 6644342851) (lf 8855486620552901755048) (lf 3211569)) (node (lf 1892519) (lf 7315529805) (lf 1957999) (lf 3375461)) (node (lf 7449468967) (lf 186923151294484) (lf 811059) (lf 138548666662936))) (node (node (lf 2080579607) (lf 94905178115550791936065562) (lf 1603340847750594628) (lf 3350935)) (node (lf 12819095707) (lf 15302492357) (lf 130307900137643) (lf 3162431)) (node (lf 128105521160357) (lf 5436465223) (lf 132507192090855) (lf 3342701)) (node (lf 1369121227842879528) (lf 14832722075) (lf 1153058409375531192) (lf 125356405981236))) (node (node (lf 119309428007063) (lf 68723570860061) (lf 1612349146651181094) (lf 3244303)) (node (lf 1400997) (lf 1477224663142154308) (lf 68727060930661) (lf 3195211)) (node (lf 15772016811) (lf 14966972615) (lf 9372026984762366017742) (lf 3408249)) (node (lf 33538661834773) (lf 15101304989) (lf 141304224653533) (lf 139650460008506)))) (node (node (node (node (lf 13691617436) (lf 128657893703776) (lf 13691617436) (lf 13691617436)) (lf 12349390998) (lf 17114587343) (lf 140754603065566)) (node (lf 4093878293) (lf 1432179320012783646) (lf 136905372803301) (lf 3227941)) (node (lf 1026919682631073957) (lf 1486230763086635074) (lf 132507057823949) (lf 3277149)) (node (lf 12684992677) (lf 132506252353741) (lf 141303419347153) (lf 3473791))) (node (node (node (lf 1677893651) (lf 131957099724906) (lf 1677893651) (lf 1677893651)) (lf 136901614280873) (lf 9445746397715736690848) (lf 1157564759124345056)) (node (lf 6375612447) (lf 1613893) (lf 1925227) (lf 3391797)) (node (lf 31338833174565) (lf 14027432139) (lf 62129856929839) (lf 3506533)) (node (lf 12819243183) (lf 188022797156374) (lf 25233924152) (lf 109962437656616))) (node (node (lf 10604445847) (lf 103916399583387) (lf 130307766132933) (lf 3514795)) (node (lf 14966841503) (lf 5302198343) (lf 129758144315562) (lf 3350935)) (node (lf 8560118005452542083208) (lf 6375989323) (lf 140203907735783) (lf 3408241)) (node (lf 97318457409704) (lf 122060556288154) (lf 8389615675) (lf 136351522422836))) (node (node (lf 7969822186296669536392) (lf 11658900734477227884572) (lf 128108608413863) (lf 3522835)) (node (lf 29140078370853) (lf 114912455614661) (lf 68727060930605) (lf 3211601)) (node (lf 1417261) (lf 1712209) (lf 9372026984762097385646) (lf 3506553)) (node (lf 11363464596172608782372) (lf 139103322218653) (lf 140754468831452) (lf 1884262))))))
set_option maxRecDepth 524288 in
private def p2464014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28863cf858d0ec71d943b14a1f85c628761c582f6943716f44bbc977075d240e08d849108d51c2e3858903040128661718942942f13944e74a158a820b8c509c8dd0c1d19de33b802694230b8c1de48f191e216f2507c48b08cd1cae396872a941b177427385ec8e971d2c2644a0b81fa1162504c5df04e617c2503c053077528161538620940723443c4475d8f321d72500c96b0be127fe2f689fd92d6183a3bcc7790b7d27ee2a089f992fa183a393c9130e4d27de29c844908e927d608188ca93c317844f049f389c6115a374c6e9004d27c6023820292230e2c214474592221daa392c79d0e1f1dec3a2466385c60e2c1dc870f0cc61c9421449ef8e221e343b5488985c60b2c1dc8889075d267e4cf85c093db09b42f849eb92c61dd24f4c66300a61c3c1dd49e78532279602986ac93c70f842ff49e18a76183a4efc98711992776136860493b708fc2e849d9930e11624ebc5c5113e116242bc5b910ae170a4eac1370911274e09b848493a30fd430149cf888a11624e6c6290c01272e31485fe9393152423a49c7880e183a2f9c3e50762251c2f949c5827a162a42cc8590e75270e11a820a93830b8c23c49bf8a9211da164c2c908ad26f631b85fe9377111427782cd08ad26e601d820e936f177427685ee936b189c2ff49b3888a222e27284568c931e14324464b8c960b14445487b90f6009a437c01710de1a8a4abc95705ed1a9e10080a30761193e01386770c9e1a9c09249b189a21324198831e8087010c10049af808e0eca434c8690e81199e333801690b724942f8477990b61de24d6c047076126ae16584569353261c22b49a7845617024d2c1e90c89191e48484568c8b191c32249a385c60ee24d0c5bd008e267e3bf865f07612496492878e933b011c100499b88ae216c39d49998bba139c2f686598cb21e2a4cbc73d075d1bd63c186f485270d0416b429185260064148421781ea085c1074995826205824c9c563132304d4241498f869a0b4a4c6c34d05ad262e2b185ae80cf089c0028066910f0fec443498986ea0da42d746bf85d61202355c6ab0d7d261e44f85bc930b076c2d749838b6207042d3470587661c1432cc65913031ddc2de497f8c2625f63ce865b0b791bce3b286f292f704c410f497989c6119a4bbc8ff0eed25d60cf801e92e708ec2e949718482174a4b7c2410ba125b6331870f077125ae3cb878892d3156445b46ab8f1a1aaa4b3c121043d237646e83b892cb1dec38949638f321c3a4b0c8d10e6d1b6e013829f0cf21d6c36d495f87260d4a4aec44912b70b8c23a492f8236128c28584688e430d64497467d8f061c8232bc0270cae19f24acc27304a5255e3a087990dd9255611a85d492a70a1430249518a3e007a4a7c5510c1d25363cb87369297242446649298a4624a24a4c8590d81251e42c8706928b15044a1c44308e92506221854108ed24fe0988482927b101c309493b8ae6187a485c131121524e60e4802e926f124c2e7493585b611d2499c2350ba524c6205842f125f0d6c307492d8f1a1afa495c8df0c1d1ce63c687389253149400f468b8e5a1a2a493c4ab0b9d196e32d87788d1b1e0c34649258cb61de42df49238c260d9c308468f8f0a1a3a490c4f71195247e1dc83650c1d24762a2860e92370a1413246ad846a087232ec65d0d5924662dc86bd0f321da248bc529003d24563bb89138f1a1e2a488c6590e85243e46d81fe8d8f08e410f46618cc21b1a486c7770b81242e118821e8cbf197c385490987661cf639e87650e11241e1d98203120b1c2c481c72d0d89240637788ff8f1a1c1247ec8910d8523ee31b88f98a3a180247bc5410b8a184447ac7750f2f1e643cb48f38b8a23c623a88ef91a21dd2476c89f0b8523ae3bc877b0ec123a6221845a91bf237c3cb48e78ee61a9a365c6630d95237e33187750b8519d601388df0ce9239624685ce91c7144c30048e185ce0ee41b3847491bf192c347808891bb1c4c3bd879c8dd319dc3b986e891b7170c44ec89d0d7d236611a821e91af124c46ac6390b9d234e0f3827303fd23463cc8740919f0d3400f48cd8596116a465c44308b1229e31783c50ba50d0e1a188a6919311ac234834f0a42007a463c46b08d20d3c16948b986f222e2462c57506f200ba461c17b09c1230622284e5099122fe096849b090922f62ab84e09177111427684c68e971e243cc874a9173073401748b78c5a187a45ac44509a122ce1a28197003d22c61538624915f048407d48ad82ea09aa455c539103922a61ed826a914f0d142ff416d82da099a452c2ab055200ba451c565114318a430f489f8e7222763c687768e8f1d943a3485f90be000a44dc2a704c9226601d83b0912f03f4236489585b60df2449c2c508ad224632e873c911f0b2c1d7488991121c3a446c421083e00ba445c64900052226331870290e3000c0828870910f0fe400f488585122182441c4dd09c2068c440c345003d21fe046886090fb03f407d487b8cea21e600b86698c9619a243bc53908ed1916322800290eb01040248873800621c600b864510df1e0c333486d8c4e187a432c8650ce521ae38788698cc6219e3ba85bc90cb1e0c37e4863854e098a430c51b0a32007a42fc0270c921e1433a485d8cea009a42dc5ed10b3196c3c748578ed21e643ba4855846e0202429c1310909) (ReplayFast.packedGroup 6 0x183c3ce86c116721cec0f38b49168b29241368b4496931e7c3b181030ffa2ba4271851d10060e0c2c44ae98bfe0f845744b478c1e1e743cd86cd0d822ce40f38b4704da08041298041008e0224349868d0d2a039c3d0872b0caa0f8c2154b478f7a183c3ce873b168b180c5a086009687162c2c481d307052d0627183fb110e218429488010ffa11140818458967f11343714b3d87ce2cee02483b09673079c138804904010cc6264833109a12cde07a846a966b1a3c358816b04ae2cce019808896631ac442e4b2f8a2e11b2596c00505f92cae2458468965313e41c48588964f039c2164b258206236c5244b2382061172590c8490a8220ea33ac1b30ce92c7e2ab84808f471b443d14b1d87ce0f8c43c4b1b84522c2e0f38b0a96330f8c1c24b178ffa12343ff4b15808e1e92589c507002e1d5a588c4ab10952c3e22486e0961b048c42f4385870a10a2585c26f01fe07fa0a5c12702952c2641f838b10212c1e37a866695d31e743d0870712ca2ba4371496d92da1dd2582c2bf01fa11aa581c44916030b8c5154aff889215243708afd8f36183a57dc37905d92be6246848095ef074c2c64af5853a0a6c43d4af3845216fa578c4930ba12bbe2e9823b0f552bb632486838d06016a575c4990b9d1ba614d860f06ca1ba41744ae98e560ee42148ae785760ec41d7804105ea0ccc56e4ae5878e25ca571c3ad04092b860f386e095bf08ec2e84add859e19143724adb85361a1a4f1c9e308b92b662238443075e0ec4165804105d2000c37549e389c6278a56bc3e315ab0b341d74ad38c9a1be2568c69501cd24c6215893107c621ea567c7bd04521f42566c36d06ee0c62441c17b11050e0e1c4838310f52b2e0e381cb01f52b2609a8488958f05ec54d84dc958b2a6c26d4ac3892a1202560c5df0bba1fba55fc37705e126fe22489be915722ac55ec84509da20ca55dc845109620f4558c539098d22ae422878d10651e6652784ed08ad1e3622284568edf1dbc41f84ed10591e1e1bd857f0f0b00a421147838b2a166c26d477b8bbe176c3fb477381ba017a3b8c8ab103d1dbe27384f710551db60c984dc8ed7120c244830509791da626d872d0a691d6e26e873581ee11b2399c10311a51cc624c85d48e5f12942ea472d89b6065c27047238202232a36fc1bb1561005e36f801680071b7c00146a98dbe1aa2013c723004d194e39186528cdb1d6c33646558eb61952328c75b0ca119e63b986788c9b1dcc32646c98ee61b2234fc7730d3d1a163b98684889f1e14227471d8f0a1c7237bc7850ded1ac63c286b08d3b1e1434e467b8f0619ea36bc7830dad1abe3c186ae8d471e0c35146818f061a02371c77b0dc51b863c6876a857b1e3415e46cd8f1a1b3235dc7990d7500e637080388da31b8436847178e5a1c5a2f3c7870bcd16e63b885b88dc71db42dc46bb8ed216e233fc76f0b71113e398844e8cf71cbc22746798e66113a338c735089d0af637182bc83db1aec0f640398cfe00e2013c67b004d19b633c8026802f19c400b466b8cd6005a32ac66d002d000e32a80028ca7194c00146518ca2000a326c64d000525862218960957314e44ae45d78486175a543c243150d2ade2ed86109177177445d4ab586820ca2559c4a70ba92ac60c981e0955f02cc2008aad803a0a5a555c32709bd2aa619384da954f16a41b785b0954b0c9c2b584da8ecb0c9c1be47518eca1d423c5c78b0b812a8e00580829543135423448df91be28fa360c77b0d812a7e08c84688e9b1e343a64a9d85a211ba3c5c78b0eed036606c82649537143c288801e953321843004a9782e6098a339c673004d2a561f5827b0be12a4e05082008cdf005c391866e9523138c2364a8f8bba2a3627385ee92d725ac5064a8b8bb617ba324c649000519a60eb80170cd21ada2ebc4b1078e175a544c0f904c52a1e00583c701011e2e3c6878b0bdd2a162b4862495071524307486590ca009a540c17b04c507460e8812102b529fe25385d094fb101c389c77b0e260eea3aec5890e831d743a04a7b8962175253cc407077529de2c585ef12261d7a53ac2d108cd220e13582630152220a4a8c51309b914b629089508a5714ac00e852c94e704c410d4a71826e088a537c01b003214ba536c2e30b7a27ac1df4a378f1e1ca41f58a370be129ae2da85b7146a1842534c2ed06d60de42d54a67854a22e2532c5b5121d0ff61fe83ff003d298e1ab83b894c3006c00e828e94bf037c1584a5d871614e4273858894b7083c10580af009929661a583a293b712b44ed476b8ed616e252bc10f08d129562b382a90c4129360818a4d13e9294e157862294a30ca41ef4a4f8886111441a474585c616e43a284748ce71e0c3394a4d91fa07fa4b0c47512c2115a4f7c5b913de0ee2525c6430c3d1d663c187588d0f009c02d86790eb61a1a524c1e703fd291e1d7873d08b5291616582f712020eba521c62d0b9d29062ee84ed0bd928fe2ed89c6947b176c2f64a3b89ee0b2c51cc5ed128f251c1d747078ef61c1a511c5db14451cee3bd873a8d131dec3444a35946a1e7a501c5db09ee251450185ec8de31dec3784a37813610aa51ac74708e928ce2f086109463110c27b89aa945f14dc26e4a238f1a288a516c6290abe187a515c3b908ea28a63a38714944f23d43074a258e4a183a511c78b0bd9)) (q (ReplayFast.packedGroup 6 0xafc07f840d081621742a381d316d61fe41c5858c96d712945d7846e81ff011c11386c10e0e080c1d982bf02061ff407e820104da26b41f0846b133e2c5c57f880081cb178c5dc893d053a0a6c3fc838b01fe102c3068b93176a0e2c11387290ec216340ea8b1d086203945b588790dde2eea07fc38b000a089c2f1860f0a8a2e4c07f8bb58d821bc45da8bbb858e2cb207fc38b0e521d844888b1d03aa03fc2c74bb98bc6101c30785370a821ffc24c8bb7826e120a5dac22700862c2c43c4bb388861b825d8c03304b12ebe2718b42970f079c1378b8696ff101c5bf83b096e70a7414d8b728ce319c44be8804975b03dc26f4bab81ee11a25d4c48b0a3a11a204ec38b122202742174ba7870e13a42c44ba5800a0be2593c383164d2e8e073866d0d312e7e0298064973304cc10d4a9383ce2a4a338c6710ff519d60f3820104a6094402080c50ce924c65c98b9f066a21e2161c29b053a23fc16146719732101c3de86711261267e28986048ce30f9c1f18805008e089c2f1861305360a7430781e7134e2ddc3bb88ff125a080c081899f0cde253c2a68670952709c4549493187ce20142f1861305360a745bb893097432c7442e4b9f8c1a2e4c2c4833d10f12e760b5825897332e6420387bd0bc6184c14d829d100a178c4d3899f0efe1cac4f44b9b8a2611b2021c1e704e2010a5b5c5e311fe24b45b78b0b16d5267e11389a716ee1ddc47f899e97331ef420388050bc6184c14d829d16ee2e64498caf30efe1cac4984b998452170444e8b3896ef08a45bb407b80f61f425cbc2750bde06141284b958a8e2bda5c9c29d053621725c8c5030e452e3e309829b053a17c42f6842913d209d419b887a971b0cfc1d14b7f93d210ac568c67301322b42060c0c1006a0222355c0c316fd03fe07f8b0b03161aac0a64b7d8142236e46d820087d32e045be8088870b0fa41c24b8b80620eea5c4c54910712e1e07f82048d2f1a5c42e80e7070210ba5c2c4c302d52e0e5858872970300d41dd4b7f83ce2c2c100865500661a4c0444b7791b62c6a03dc07b10112db605e842a80f701ec123877b16da2ddc3fd4b7d81820eea262c66f0d6605aa008c1e70f1e1e2436086e30d96094c12884c502d6004407f808916f701041024b7787ca28243c487970c26102c206861104e6079c365825103662ddc1294b79809208125bbc78f0e0e21743478b6f167602225b7c04107612db6123807b0ef62dbc5b687fa8cff1d1c33f491f881e247a46ec40f11ba253a5b6c7bd07ca28243c9872b0f121e5c3c786c105360a740f3827316da089c3d58b790206081402089e916ee21725bccadf169e28fa5bbcb630dc52dbe5b787c10f920f9432c8a0896df0a6c14e8b6f10462dd611485bf16e708a40f382730eee1dd4489892d0d9a28242f78b1b1672080419e80410cce19ac32686bb0d1a1abc226808916e305ac12b4b6f96a62db61f28a090f261cac3c487970f1e1b04383829b053a079c1398b39161608040208b6b858627a620589e8858719cc161885c80f701ec3e84b69888a1f6a5b3c7dd0a821f625b2c6030c0214a4443499f8ce6217458e899f008a00fc161c66705861922325cb630c96116a5b1c4470c9101ee03d87fa96c30ec419c83b296bf1aec39b4b4d86ce178c20886bb088e2d3203dc07b100d2d7658e89ac95b70a7456d407b80f62d5e2f1880880f701ec4044ad9878e2d1203dc07b15b22d5c56787c896b316f422286e10eed2d5e56c807b16a708a44024b518cae19dc375868500b601041748a4d85960eca498ca4d01ce24c2338c6e107660adc3384b418b821ddc47f8b40969b194432686930cee02240d98258876f19cc42e8667163a0b341db4b418ce619dc42e8667163a0b0c574864c95b301ec3de840715b12ba6020899e85870b0c1d74ad993c6079c309829d053620142e087770efe1ce4496872b16722c2c4988a4d01ce011c5a68b410401293634a86970ce62c744f4c7210851278e3ce865b085b1704402407b83ce1ef42168225044e1eac57783c70ba2003c3fc840713c61ca43ce860f169e040c1658a4d07c2180c2ff84e316b2117405780ad0e6e27a403d4a4d911224443ff84931005278e39d870712ca1b8c1dc82df05c62c5c08182cb13c62b62374c121043510b621684070f7a2ba45a98b570f3a2d641fd86e916a21ff2374c60304da292435e89630d8622443de8b570f3a184c14e84e303ce29341dc86bb088e1ba45adc2cb08b92d66494886116912d5e39d86c114922d061368b410c052d4e29b82470c0217fc13683e107f6292414786bd0d8a05fc0cd87970cbe1cac309829d05362d4c3d58aef04760f1c2e887f9075e0b2c5a74b53885610a4072837f070616b44014ae995d2040c2038b5296ab15043ff4b5383ce1ff45a785d104761eac5a68b518a26147440089e110052d3630085ff04da0f845a64b4f8ffa2c5c24f854110052d3602382010d8a197c4d64b4b905a14ec4154ae9880e040c3fe8ae90a2614745a4c8010a76200a574c10315d110b6203842c968f1ff45a2c4a50b9d10b63de860f0f3a1cec3608b0b168e2d1414e860f02061e743608b0b1672079c3d0872b0f361b3439d87fd15d22d04289851d0c062004401826d167e080412980410172193433583e3071210b2574c1e715d12d1e3de8b470536) (ReplayFast.packedGroup 6 0x27842a2885d0d6205ac12b809516691a5e1398a090bc617bc4e284e715e613f414d8a210366151434b87a30c1d2bce14d829d0bc6079c54980970d7a1b2c3cb82570c1e1514598816a81cb039403242bb95ea0aec5a64adb96762bd2260c1e700260ccc59a83b4889f178c26040e581ca113a260ca09138a103c51040e581ca20121c3c3870b11039613985e303ce08a42df87770eea244c49686cd0f2e28242f789c517722a4c27e84e709820944072861089832a4c2f18696889f09cc2f181e7108e08a45928af316ee1ddc3ba8913125a1b343cb8a090bde2a4c19e866f0eaa1414227825109821842227c5e316e50ade15b879d0f36259448983b905be113a15bc1b30bc6183c4f085410a8a0adc22780410f1e2b6c3894b458bc62dd23cac4fd0f29113e2f18a09138a288215bcb9304e6178c0f38b87040a040c5108a090f1e1c1c37183b5056e113a510c3ef07da2bd23cac4e70d2d1b46368879480cb01943de42718cbe16e2032c271164e01944038403048e18d451083c107ea17fc3018a6103460a3c05480ad07be10f41b483a4944318d4201824707ea10ec2ff8603120b02b4344c1a3051d05362f1885d17262882032c271164e201c2f18803029a0f141e087ab0ff2089c02380430f3a184c3078b450a8a1ff45c982cb120a2eea021c005008e089c0f387070d121b0437183b300ca010c58582c7056e01544394b458c1e278429b854110021ffc2898af909b6161e1b882ec829b18d45778803168a1ff408185e303ce089c0a6879d0d8227c20a6c227020618d430785410ffe2bac3fc8005008e0b2c10186c311221974591858702992d1631a8b4508a22d3c3ce85cf162e1fe44b289a2969f178c3078b4f0b9d285e0818a16920f0b2c4834905920a0eca5e0c60f13c2150441a427184e21ef25dfc2cb135d2ef637e838c858726cc4a689e084e32c9c13882c3100d2eee08181e716162ce41018879008224c45b18b5e9773178c14d8b9d8a8e184248bc527122d2dfe16589b2885b0b1c17b4271900e2d4c216880516a6178c40185bf0eee1dd439c892d0f2e2c6c309860f13c214dc2a0854510021ffc5bf87fd164a09c44988af496f30e345b0c0170e012d360f3827116f124c616684f916450b0e5a98931100620142f185bf0eee1df43ba88ff125a1b343b1879716160b0c49186110ff214ec2a3880103ce178c208885d07ea2ce433a887904da0b1c4cf83b30ffa01045a6493196a6178c40188050b7e1dd44b187970c1e14dc2a087ff13aa0b6c1dc442d926219843c0842c9263200c5b085e31262278c3084931881e10444018b610bc614ec2a3842d0eee23fc366893110092d8640282290b7e1ddc4968b1b0b7e1df43b182c30eed24c642e86b10d1e2c6c1148b3910f22d840f3804101122e72161c40f125a23fc59c893116de0b0a5dac805175f2b3c2df4a218a8e074c51043eb87d609dc2f849c584ea239e27f85ee8d6b250427b89c51195052e33986770d6a239c5d7814a9767063c2f74baf83b2062c13a85ee975713d42f74a2194421842593cb270fa12dfe289848f175613725b8c3e5104d2dae04e82f696bb0e2419d8588964f01ec4044ae385ba0ee2150c0270dba0a82008c0c5002101ee03d87fa946b0fb41f7814715e925260818b7b16c5244616f83b88dd70f1c39746978cde1acc13981e70d2d06ce13985e30d7a19843cb87950c1e28242f7854507da0fbc27f8af480f71ef403d86eb080e2442008c1e70f121b2c12881b3004e19b43598693002124462f186130f36244c398c3e514111c9e234846d094a0b4a378c94914111bae13985e303ce0a7414d83e514121e3c3c487930e0e1b043cb872b16fe1aae113899c8d332e4c59a8b3f0c911a5e3558b708ce31b8c3c742e18aa20b8451a894e898b1ffc541880085fb00cc5c3816a857705142c6414783aa13fc2c540ff94121c9c21440e58a8e131205cc66f0d6502764b186ec80f71ef4338807b100e18cc07280ff1006101c3d587a10e561e7c3b1879d0e1e259437886c10e761e6c2f181e7013a02e4112869705761fe41c589110b1a16241f08147028a138c30282fd04da2b8a15dc22505751a5e3d585450a8e15043ff86790ff20e2c488842f07ce1bac5d14679878e1cc205cc7a10e561e7c3b1879b0d9a1e744b286c10bc6079c5858b390cf21a643fc838b122210bc2c6858907c22c740e984e30d2e181405c826d04a51a663ce86c116161e7c3b1870f0e76079c59346798f5615142a386790d321fe41c58b51885e1bae05d83ba8d3315043ff82e9878e12640a0c23b0ba902763d585e303ce0a7414d823b16ba02740a0838b0ff20aee1e385d5094a12643fe8bb30ffd05063d581410ff224442c683e703aa2d420a0c3c70baa129424c858d0ffa1ffc0a08940813b15142a0866d0cae1a6437583b9013a1b8415d82e896bb0a6c14e81e716162ce433c8545164e1fe44888b51963a1a5a593c7ab04760f1c2ea84a509321ff43ff810308862ca44a2820308b60acc43a467990ba19b458e8699164d03fe40184070bc6079c309860f13c20a7414d8bb90a8a15043fc86730cee1a5404e87290e0e259437183bb07720aec5a88678813b0e2c217809d01cd03962f181e7044e200c072879d0f3e1c1c36087631616010c023820301fa040c1d98b5d0ffa))) (q (q (ReplayFast.packedGroup 6 0xb341628870983706d45ed4c19877a0d8c1dd4873820221ca60bc4ab18152bae1e08aea9213011c48446f18de2234a60ac56d170d304e2b4862097db18a43104b2d800a2cb45f682f898230ed413c8a64981f035402f4c0d892e24fa484c2cb12120762605c3c10b9d30260298222980f0b8c1658ba4980b048c36d41d9820607642db88cc980715245194c018cca001a5ffc6290c452ff61f283ae97f7112c32640bf8ade107c31240bd817a02fc3094bf9837e07825fbc6250b2a188a5fac02900bd2fce090822297e317742f84bef8462083a352c6a5024921be437812497db0d5c1c84beb850a0842587c5dd161d2fa615482628073010401c4be78ab2190a5f2c17904d52f8e1b184749223103c4884be18a7628ca5efc6550e3e0fc25eec49b0ba92f6e32482ba97b31c841c648e784f2239a5ebc5c113d727ac1de4bd584fe19543694bd385961c2a5e8c3ed0bd90d861b08bcf856a0c7a5b6c40916d92f3632a86d304f9219e35d8866808708ac0214bcb8c56187a5e4c333066a0eba5e3c0a3013e0ec25e2c5450816183a008c40f00212f0e20b8622977719642f74b8782f213724ebc229020611144eb4b778206275a362c41b11451b0e34780c081c7111c322406785c6001402386c30d7a1b1437989630cbe1a2c17d89a30762019c1bf840307c2038c5bac43d0b8e10e25b9c3ed10e52d3e1658b4d8206291a5a2c48309122cfe24c82ec966b159c592c2ad0c412c2e5b7810515e70124577c2cd058a21ca56dc449145528d606980f2939f04144e74a138a2e145400f4533803600642994a03877a28a423c494986d60bc2483c2e505ce217a47dc28b051a007a467c6010bfe0a2c14688ce91f318042ff8469016625d2385c0470e160eca44ec3a1088121de132819504d51eb62c488eb0b7d1e8e0d781688f2b046c23447418e721d7a35ac44516be285a34cc5b703fd1a5e06980f08cf708d446c821b054a017a325c11b07d3145c28a820b041e02bc00f43b584f2140c2f742f58bb613dc2218541076a184430780cb05ea0fa423a896114061d0c38783390e72244c3b088cb0bde1624051818d0cce1c8433943e98a82176c1da861105ea183c22184f707d21d843af873b1226232c22b85ed0bde130619c80a3031a0bf2227c23504350fa62ed8541076a183c1b182e30c220bd4065844309ee162433986fd07d2115c44887910bda0cd4213838c87d30d8c199840707190ed62a084430bb613dc3ce879b0f3e1cec38789130ec6232c22b89410d6a17b42f7858b031a0ce40d580a30cd10bf643c82ba85eb150427b81b5035a25043a0858a85bf15cc31242bb86c6032c42e403d807a07a410042b78952002c18b426f889221da0d9c46108c60d4a093c805024e0a6c14e8b448303155c241412780ca2c9c093880703ce06cc1368181078a0f043d587f9008e1aac362865f07660afc16587fd0a3a127c23341b383ce06041e283c10f561fe4113804703661ff40ecc103120d06ce31c88f8830318e40f389370ffe2bbc2e78227008e127c25587fd0ff2040c165820311fa23a20a6c40f129d052e1fa80e4824f01945938805024e201c114826d164a1ff40a2c3f50a3a26f2093c229024e2c940a28806824f201c2f18583053609bc0a2822903ce040c2df87770efa1ce4496865d0406010432586e10d4a1adc2218126828b23ec3fe4127824e07640a440e58c6e180a032c0010f79010e02389a7113a0802011c18102d500462a282df142500060328b2701ca008c401804304e6178c0f38001020613dc2f7878f0f121cec36086cb0f2e11641298bb9124603144a4885c800309cc2f181e700021e24365879704a618444918010800309cc2f181e7084a28242f789c507da0fbc2738655002e21e433386930e021044207885d0a8e074c5dc879d0f361e7c38786e30d9a1d8c1288253035e0224000867b0b1a11ec171838c812b25941de40438046200c021844f0f1e1e443b187890d961e5c0a284ff09fa1b04306840f012a0aea0a2c60d0bc616243908095853a0a6c33b81e704e6183451a8b930e0e178c0a28333012a0ed459f80410c99051651a814715b5025600a84c08087183414d82730bc6079c227878f0f221e2436087630d961e5c59c82011616010402187950b11010e14d829d0bc61c8434c402384e6178c0f38023078a0f0402180950c261e743cd896512261b3450485ef138a094c27e80970caa1a4c1f44095812a089c15b87ac808709cc2f181e70f6a204c11386ab0086001436186bd0d761e3c3ce865d12c6184c30783b9053a0a6c23983650295008e13985e303ce109440181450c261e743cd87070d821c3c48986cd141217bc4e2825104a613f427b84e7012e195433788790cce1a4c35986ff004605ac0108547035e1b8c0448001008219ec23d814d071a0bd41d940238046009417e8088828b200c0a285e30f121e5c307854503ce09cc3c786c10e760a6c14e885d0366040c27b894908b106ce0a285e30f121e5c30785410d2e02520a2c5e304e617bc27b84e709fa2714504809505360a741f78a210366195433786930d66178c2a2860f0f3e1d8c3cd86cd0f3a1c3c0f3869702d6095c0448041040a04fc0a2847b06ae163234bc225162e175204ac29b053a09cc2f181e70d2e1e3c3c486c10d961e5c1008b0b0c1e) (ReplayFast.packedGroup 6 0x33062248cc09aeb13dc4ec4d738596324a6b8c28b0a4a1802588c4e310660a4c16b84db068e211418c84e5162135be2d685a70376064c25181de9adb23bc2e14d6b89461e526b4c1eb0d75359e248810f118d25e63b186f30b1225e417b42a181960d9c1504d658922120a6b1c29306291076157841d0c49358602e82448da309cc64a86d104a52fb62b38bec9abf09cc5464d5d846e356e157805d044134ae2ff8d2b01c921f60b1887c9ab315b42b5802e9aaf16bc2d3819d03bd1a7e34f866a9aab08c45394d53846232fa6a8c80d102e26dc4084d4f890604e435f4d4d86d60bb2534c1df14d1352e08a820e9a9304e4156821a9a8f15cc2ba802e885b2f242164b038a922c0a4f5c9eb0b79351652a86210aca00ba6a1c0f909c135064b78971078e12da69fc23b0472003254bc287152d34f61188c408d2f110434b84369a7704ac6174d3981f6082c69bc19502f934d61568cee9a6701740704d31821e11aa697c549144a26fa696c6030bfe34ae29188fa95f7120c57d84849a5304542364d27849a1322692c00d062505de0bb802e9a47065c3004d218892215a68fc0f902fa00b45658d1d8912120c24782ec9a3715d43104d19826e04ac25d4d178b4610ea68ac48f0d7d344e3028d1185120a1c00f4d0f8c0617fc14489169a1b18a461b43fd8c6e0ff220dc5730c4a0ddc24442df88360b7a685c191179907fe08288cb032207fa684c4950ac20bac2434c5f888a317a683c421005d1e5608d879508d60d3c6204d0581660a524f4c5bd0efe1cac3ba87970eee244c20383e5147e176c54a842b134227a430980bd03722e8a681c3e51481340624c831506220f1c0064cff90c2137267ec289050e097400f8887064a0f7a659c21f090a32cc24140d981be03625b5cb6b077933ee30a87251901321e2a08c87128133e642485db109533de2b78cf5855e00ba679c3f907f623ec54c4c35986a17fa3a4c7490e2e101c4d14a29880e28521dfca29077d33c624d848299df15d43124ced81aa0242675c0ab01e133a627387da99cf122c2414ce585960bda671c48f090533860468268996312bc6584cdf855e3376156802e817302e43d14cdb80160f3260fc5650c3d2d8622288568f430f9420388890bb61e743cd87a10e0e2594489872b075e0ec41dc8a3d0be2307c166809f05ce140c5b0415982b200325c6c369171927fe2ed89fe99b3064c0ef49fd8bba27f45204cd7945211da66ac32705d9334e1658cd185c62582667c7ff0ff6200c3fe844307ca13dc33885ec999b1fac08187ba880300642004ccb8fe213dc3f54cc98bbe1f9250ec2cb1439331e221845698571f7461587d8998b10245864cc386d20cfc1d34cc18cfe27da65fc12f043532f607c826a99730ab465c4cbb8ade187a65cc5710c4132de17182cb07162dac4d14cb5839a15ea18bc31706320d1c16b4cb381b622e2658c00b02c132be0e5802e824f07bc093400182760002032c60900c901ee0f7807a8f3312fc3cc49cf89e2273a2bcc0a7003d15de2bb802d0af10e1613d8384824f04ec09340018c12000251cc5dd147101960f78064972f177c5cb407b8c1201ea57fc5e115fd2dde1148b769897111462543eb8bbe0faa4e2c5df1389272622489c8992b177c64a4cad8ad212225c2c18517091afe35f802e92ef25dc2e24cab8afa2eda654c23b0dd5329e3ba87971941329608a8a5a870317c42158191017a0e02651c2410ba91d761c585390eba2ae2650c40713c1327e153821a993b31543ba4ba18a862e8264dc2f7084e268a64cc23d041d325e118820a992b09cc2f74935926a0c4a5ddc26d1775324e47f83ae992308d42e846a38d460492647c2cb07ca266a632c44518c9323636e829e9917154c55b81b519012f5619d8bd4991303f44ec4c878e4a18525afc10316be2332500ca010c2132161f28a3c99070b3450d4c81888611da63fc11f01f531f611d805e98f713b422289b708b209b407e820a98f313ec3334c778a1a17fa63ac613018e0eea639c3ef0be10b1e1f682c7075d31c61658a1a923f258c3cb891e98df04541084c6d8f3a183a635c79d0f361c1c4898c57075d25e615f897886cf0d641b3858890a712444294c69846a296a633c2270e15319627289d898c7088c0a7821c98c316f444f845a98bf13b422c4a2387ca288c3bb409981322d865b0838e933713dc4cd4a3989ce28e252ec3e514191d7e52e83e50ebe31764898a0c8e830e2c16585890e82115a62dc963122107b632881ec98b30afc2334c57857e25e42f64c5592c6268a629c2f1063131462568c4f84721742626c28504c5312e27284c6989305ec26f4c41841e082c0578c40988f082c622c2810506007a621c20f041611a423580af069e31060d1801e973b06b45ce4c3f8bda17c427e82770ccd30f611f8241001930ee1a880b3003d0ff661b83ff07fa24a461cc2870c0130de30185ff051224a261ac861051a180a36bc73b0d821a6422d42c98a020b221c2c27304f20a7c36b866687030e14214842b0702026c43d4505802e1d5c2824c338b7e227c4d94c3187120f8c60f4c2f8436087c616c0db00bd252618d8949062d30ae29c87da9853188c3b98222982304146084b0b96160ec2613c8691571309629c8b029847066c0f04c218152024260fc4070851307631585fe90e3)) (q (ReplayFast.packedGroup 6 0xb4c23183411bbb37746f0c0df01ae0f7a6eec02f1272071407d4dc59b8a2c9c3fb87eb0fda0bd43f84dcf814e02426d9c49f094e2c9c3f387f70fda1fbc3f48db30fe1371659387f4938320f44e08818976b20c45da884892b3079c4ac4bb59366210a1b9c76f192a1eec59187ea84b71f643ed8ab90fa5086612d802d00560afc6e284631b9e0c8c193837506d20dcc39382d306160c3424784a909420ac45da8439183a086467588031bba20146efcac10b7a1ddc48987e51002357c3e84ddd909a1fd442187e110762b3c2f281e71a4133ae1058211046633aa10ccd37015a03ec0788219042a01fc01d870510092ed6525860511f634dc07d812110062ed43be87470ffe09bc4004ddb889211da6ecc7dd1baf26bc3da4dcf84b600b40158dcf056134661698d1901f600740be4dd5934620426e8c5bd1081373e6e2846304b600b401582bf083e36e4048801b0032029c05480a50c0a1c9c169821106160c04184848f0952128421c837d0a6e15bc0be80fb0242201c6c38baf0efa1d1c3ff84771b9311244004dc584b600b401582d70526006c04882b11b73107c1ef4d93949e364a6d6c82b105220346cac2e31391364e22d87990fb6040c3e24b898bb61784421494d908220bc41c884d180625343cc4abd909e21442de889f115529ae5278dd5058631845c48840858720ac2a4882884b70b0c12d84ab093e0b5212dc2c305322af425084630946122c169801d06820d1c6248dc514d6100c20a837b1b26254c302825b01f604844048dc91b9a2ebc6ca88409b2700b46e14d91909e21446d6882694d70b0c55e8dc509420b4c1a08c490036122c25184630532364c1ef8d9104c2097429b80fb1b7e04844048db9109a205c421883b159e0b8c2f0844914d6215a6dccdd10f3a1c3c32d8db91b9b16f441c4dc58942107c2b28d90957b0b0c01682bf05ae0a4c16a801d068e312424a84af1b9e2af420a837b1b8a047c4a98dc29b8b0dec0168dc50806293c14c825b01f604846e189531b1237242de88411b2a20e26e4c7750f2e184c6e3c5e1100136266e387e2957b0b0c1498dcf057e0b5c00d834705aa12542578c49149e0c2c14c8d9307be3624130825d0a6e165421b8abd01fa37246e687711bab18443ce873b0cb6116c6e9c5bd105d2af652782991b7e03ec0908abd1ba61d1c23b8dc19b8220ea6e9c79f100e37463b88610957b2af44284dcf883e15946c44dcd909a372e63088309b93213c63088329b8f213c3e68833020631826e2c6051b87077c31e85ac9b83207441c89e90fb12af642787cd10662af45bb87e29b7f082c1088dbd846601326dac8171b6a21226ddc23f041536a642884071049321e203881c984b212c203882085870b0c1538299190e1294231848d05a636a41a0840318923094302825b01f6048456d87ff19f2150430a879d0e1e36e64df8db788f60b8c4084c25880612942468c249b6b21444218825107636ce3a48ab895b7212c41b883f19f6152456d4daf909620dc697883e984b36bc40b88491086309441d4daf85321dc467c86130f3a25946ccc3b90ffe363e17187f899f720dc171881299f320644258845184a20f2643c2c3054e0a6415f82d705260b5400e834718920c0424c84b11b56100c20a8a4f19f2363c4a98605023e096c07d8121101233ec643882b105236562f08d2e990f321c3ff4cfb906e20fc416854919f5363e4248851108620c441284e508ae25346504cf9880617a467c4a4f949e20ac224882899f30a643b88d8f19f21e6c6cc8bc11b611dc62ed85dd10890b0e1538299057e0b0c1bb8373082a0dec6248da113aa1dc26c3cd95108d0b0e16182a705320afc6c98da906160c04184848f1b560c9c6c387718ee22124428884d10862094653cca70b791dc66d78d950b7a1ddc3ba88ff0f2e36c42ed8ab7127a1dc26d8cbfd104d36564208d95104536be42388211b5b0f9450d4dab989215dc1be4da988c60a9c1698d91068231241ef857704c211f407d4d879b0e10da6cdc40710450b0e15382bf05ae0a4c16a801b003a312418683011b36100c1ed841506f60b0c6d0c6410bfd0b0e161802d05321dbc4ea84b519f204ac6d4826901ee36842d98ccf8b6e333a6d4c29704b604346d2c12b01f5366e15f82a705260b5416b801d061631241a38d9307be3624130825d0aee127423e80fb01fa047c6cd8d9d8c7610da6cdcd9b109221344218c651061366e14c8d9b1b4a1dbc6ce88ab08ba369e203881a9b4b1cfc32f8d969b470f9440d4da183c2056c11287fd08ae22443be87ff0b8a0bd44274d9f8416084411e804c99f3212c41b882d19f220843d086129b3b366c6cc8d9787660ebc01d83e5041a08946cb4d9b907e20b4423844518c10b0e424885110860b0c4184d998e061c243cb88911156176c3094d979036207c61988229b2b0f9451c4d939b260c8c6894d9387be0974302499987ca26626c8c46305a60d041a383df06fa0984177847f01f5363e3b78739122636342d985dd08ae20aa6c6c5ed1b170f943fd4d8985ae0b541a3830106f9361e1918d8585ae1294689863a9b070a2400f4d818832034421c4307860e0d1c1694d7f803e0c945624d7d89ba143c54d8d7b988a33826bcc0db01aa09aa559c0831566003a6b6cd6d190135de264874d0e85152e091854b08ed) (ReplayFast.packedGroup 6 0xf7c5358605113e086474c841514c23a6c25a8e9d846239aa74dce97195e399a74cc373131a17fc44f864106e60a4c4c682d7003602441ef86050bfe29ac44f8219083e18645308e97096a354c4464e97959200ba476c5e50f650dce44f8219057e0dcc4c682d705aa37a4149801b0616136c26f8e8b01f23a344768e958832365a476c02b11da15fc749c4211d1d3a461f2881c91db15a424e88ed1cce3a3e73783de9d1b02440bb837b07bd3a2e26d81c709bd3a266f3892a9d0f1f844d787b68217042c07d4e858fe228243ee4ccb89ee32524cdca85154a304c2108619195a13740e1802e91db38545938e170fd61eec66687cf1996117411488ec86e7227c10c82bf1bde25344c682d705aa37a41498a6b003600741858373093a293c4458d970806105c4cd4d9787be10e40668090911725344454373896a365c1b98419082a00bc56481351596399c08f4373929a37bc1b94d97929a37bc1ef8091019a10e41b9cd871c5616f43bb873911fe244c5da85ef1b460dcc136878d107e365c3ed4e83805e3a06097821b044608dc02f4e7f8c7610f406680f09cfb1ffc6f8c7fd100e374e17a8802933737c472b860f0f3a1cec32d84571ba5222e6c3899b0b7a1ddc39c888b08ae368a73dc3751569275e6ee8210913f275c44f898d1cf331dc1498782913f275c15f898d05ae0b541498495095e136c26f87830ab2156c07b8177113e39de20c8e2e913f227c00d8ddd1b7d227e59387f30fd61eec66687cf0fda08a444f4e7584e6095a739c17709b939c60b884de9cdf035407c8222938f20243fd8de7138d227e2df889f11d1397e6e782109b971f9c4d187ec9a5f268c40b49d784320afc6e58df3131a0b5c16a8de90526006c1858495095e275c2ff86050c6e298472f83df101234bc0908e678446086c11987729cbf33b46f9822302422024697ce5f1082208c41c84071a5d397e2de877d0e8e20044df87fe93af007400d8e6708062af44eb8419082a397c7354e6d80be088a735c21b1cd304cc01749d78806293c4eb8e5f043a086c10b803b0e0a20bc420884d09da191a733c3df012200ac01480cd0b0210e46e14e659002398e2a487fe9cc304e41114e5f900a37cc11285bf0eee1dd439c87970c1e0b0c40085490f3220ea717c30b061210da6e5c219057e2fdc4c682d5082e272c24a84af111a293c5cc8133044638bc3b98831109a1f2c1198dca9cbb040c3f04dd18e76196c3cc8dd09b971f840818dca9c5f20047178e5b905e368c50d4e598ffa29044004e579cae150429d88349caf20dc2a4883e9cab10541be4e539002139c4014e2b932e38ac50d88411366211a728c17309bd393e203881e8ecb107c2b787649c9b2e240b98e4b89ba137c724c3270afd391e443828716c9391650688029c871fcc50487de9c8315bc66f4e3f87ee007a71ec4e719f538ee2de8e169c7328243ee8a0d0fb509c63f9884110721f7c1d7844903ce09c2058c0b11c7138de50687ee84b7096c3ee4e2d9086205c41d8ab91091086671684631c6e086271cc0b3042138de1a687271c6b0f8415f8a1b100938ce119820e955705c4555802e9c6309cc3e84e278c7e24ca4cdc99b130225347134e2f9b0222443cc499b905e21344cd88469c5b263410c4e2b943620ba714ca1b1099389e39c89130bda222a712cc450421388e3928c029c43211440c884b184e20f25d2c8110f8a20d45d287b29c3f0f942f84e1d908a214440c884b107a1d7c41346d183ce1b42708c8411c2221324ccc851108a213c4258999104d384e70987f49c370d041694e1991de09ba70bc7f3109e01943ef4d5f8eee1dd448987970c221fdc422884b1abe1f8a70ac7f510a2384e03287e09c23205441188390ebe211a707cb270fc92e961718ba49c1b213c42088151072300c1718e0b8e4a2722704c84509ce212a703c7f90ffe2ae44014e058eea1e5c7004e03964e1fda700c8011bff300c3ff4ccd999a1f3a6fec30105d936063be8d8093af2c9c3f787eb0fea1fcc3dd87cf09da275a6fdc8430a9220ea6fcc79712c6184c2f08df7902237d64d188349bd721144258deb107a206439b88d11571323e4198845103221444258827088a323a6f8c84f130e37c26f9cdf30bc617843f74df38fee17944224df1906621144d9884a9bdf2b043fa85e51085361e6c3884c9bdb017c6e78082911720c4421888b10911dbe3b785ee9bd722ac4284de986120d1c16c4ddd8036007414a4a6b86020b524a6c76f1bba20c210cc219129a29ac23188a51bca00bc04780df07be2ad4192817b05a6137424784a10afd37960e48de382ea03ea535c94d04320a4c53580df13c5377642184e5109136062de880494d70f7c04789e3854600ba3b8c77114d5253610c8de306120c2c15f894d08c6123c25284a11bba2ad45c4802f1b022e240178cdf0afe137407c80db0532087c32082250bfe36446f389e31bc9379e3bd85e30fe937963098611184a15046434b89839a071426e494d8432378c180830b057e0b5c1498de10036377407e801d005e02440e683df09b6100c66f8ac908462534258811f126618d45c48a4f05322024309879d0e76116c3fe494d929a18142ff8637096a0434530494d81fa0a644a68b898ef629ae5c48850929b293c4a68c6114d525364a6884e94d729ac4194de385aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1e43028ec30bd2122c15f82d3065620143f28425101237cc2de87750f2e200440187f913c2286c0088411177219cc74f871b07e1275e40280e9113e0dcc03c86051d8a3b0c15f8c9b10021fec3ff89d70ff1326e41e8819104e16f43ba89630efa1bcc50d82e319353b16074889f06e601e42ff86051d86086431b84bb0aee386c169834714c20bbc72a82311d3a318c02e8d3a913f3b141b980e900f21814761889e9d8b0dcc07480790c0a3b0c76284a316112e0e2f18b829d8b17fc3028ec30976386c3c14ec389520b4425088fb1d83202475fc7e51a3301943e849d7880e2c0a479c22905c623ca036c21b00da088a477c549052b23bc4ad407981d20dcc03c848b0942346414a8def057e386c169801b13ae364473184031ccb02441ef4e6399d637342de88411b9f2c0c40a4ceb8eee1dd447f87970c1e2e942a4883b17fa20725d2c84317fa207a4ebc37300f212841698e1b01d2122c2518d19052a118c15f89d7174a386c6f78805159e33ac2018e6512552e963fb884f108a214441e87cd0fc6079c1148b0f1219275e4eb803b1b9e0f7c2018c55080637bc6ee8805041616f411282330efa24ac3798e631749315641e8819076631543814ebd9c3e2a344104e9b89ce162a675ce9b07bd01e60748d19052a0dcc10c8ceb00f2124470d82d3068e006c7108e5705de15dc6f7880513f2100c1ef837d19da1d5a75dc7f100ca1f7270bc7ef00ca1f6a03cc3730432118c07482951a3233ac03c4ce999d21f7203cc2bf0c7601e46c385bd0eee385c47f884917fa208203cc2d3068e006c70d84bb00f233b41ef8eb9882a37f66fe8eb5805e04e4565848880f339840178415086e10f410e8079079d33ae0748d19052a0dcc2318219057e0c2c184848f095237bc31d8dd9086e110420184151012395c307879d0cb638ec67580ad0d2e3a3e7198069046639a41104d19852a03a41b984631a3212842458e8e9d5f213c422883d0b7a11243be874713813a3e74782d29d4f1fd41f287e89d1f00a400e817d01f6202409088010ffe26fc3a38d809a330a540748d1906e539be06e8e6e9d1b366c4274e178eea1e5c70b88089cef28fc3f44e219c42213a737c0d507bd385e400853b138d346601484631a3218ec15f8e771bb318646c3429586e60a5425082191c36136c26f80f90ab605dc68fce6f1a3e088a3d7c41907be033421e42958f5e0a5444fc219154a386c44f84df14e239bc68fc0dd07bd2e0e3078b5596aa200a3d7c0e916120a5614a80e906e6118c15f830b0612123c2548b831c1e082c11287ae970718ec2208437083233ac70a8e1714360fb456784030b7a1ddc3ba892d12c60eec1dc87051d3e00c45c184031d1214dc1ec84da97071fdc41e87e30f9a0b945c14b8b884e1632584ce1b05a6136c26f8e8b00363a34015857e852b0a5415f88050c3318642de47af900a171430cc77711fe14264038bfd0ff50a566ee80e90c760dcc169829108c6086418583091c5e110420c8415015a0a5434b81951c6608cc26e8069195e088217bc83510222c2417182f683c720744ad880a81d30dcc0f185ff1396181410c80e90a1230843418403083e18646fe8e970f5e0b4c25d8e9d14c11ebe25482d111f62e2c3f9884110721f7c2f2844903ce1b8438887ae97173a9c5d747af940e1d5e752802e8d07189473d83de8a130dcc2318219017e142426d83d90c491426565802e81d30dcc0f18c1d139608642108d1f0c4a3a3c29b84bf0c0a17a42288219057e12a416888fb1d62137c1ee8805016e1d5c030805d01c203a400f817f0ff6200c5d7877512c61df43b187051436142458e83bb17161a0a3abcbaf0eee23fc122821d00a609c45d7877512c61df43b1877711fe37641dd8a1b0a12109c0c5c58d03161622284ce9f14360f8c21380170b121d5c28442718f5e1f520f1c37308c6086415f8271005202dc2108ea91a3e12fc54286230c4a14dc3218eaf06160c2425482d10872078c75880eb019e03ec00f812102fe069410e826d044a201c40287e50b7a1df43a387770d9a244c2ef878b0be20cf475a87ff08ee11ec2db82e704ae094c75b81b116613ade12b8253036205aa75ac0970cce1c143468b329d6716cc4ad4eb189b205c41ef808b003d1ebe4d787ae9d5f0864747ce1b1d1e137a480c38b05c62ff448082f69ceb177c73a4957902a208c41c884707160b8c4ab847a9d5b0b8c23d4eab97fa1f5268fc421005200ac23186250af6123c23e82d301f6007468f4ea9884208645fb4c9d993a16f2138c37308c6086413884170c4a2b2c74d83df06ea00ba74dc09100360294169830b061210e2138c373043209c405f802f0ae239ca138c2bf1d36100c20f82711b0e16f4753c02f0eea258c1dd80531d4b04cc111427188c60afc250848b09460b4c00d841f080637740178def1b7e04cc111805304e2213441d8a6d102d09c6752882307ca09c2752cbaf0eea3a8e4b183ba9d37188c5fb86429d33207c137881c9d27011c382489f9c363a2c0174373913e0dcc4c685ff05ae0b546f4829300360c2c74c8e950c823a641498e9b09be263410c8e929d431a7c0834e9f8e0a028450d4e9b86e626346f4829305ae006c16a830b1d323a5444f8da1005200ac149821908420f7c31280d514e215ea74cc3730526263416b801b0122) (ReplayFast.packedGroup 6 0x29ac00d801d05be12ac2588499157a3124717826d149e25343fe845711221e4467788069c5f098c6e8c0f7193533be6c585f48d07023c2108682957b2f0c6668c490aee395401781750e07079409981ce85bf186416a801104321e1c4a982bf0e06125416f8abd1892222e3fe87711b0e222c2de84450eee23fc5d24b11805600a4047857d04d603e42444abd8c320b5438184950022254c10c878719dd0b7e30c82d50e0600444a982190f0e333416f84950c7638bc20a8b08915305d445447038c3200446f482d504321e1c3818e9d095e2c4455e4dc38f3221644db4abd85ae007400d8e6712a63124754863d057e396c0de8abd1b7d06f60178d97159606f42d64abd84da312455e802d1b8614dc4038dd11da21e7451f881e9d5300ac01485811b852c4610c80111d3a3aa458849979cb6116c6308997109a0f944114ed19ba21e3c4db4e5b9cb620c274ec7030c320b5c00d801112a608643c382bf096a31245278e9d0ee2222a74ec10d1b3e190c75e88a90c451c0e00882190e06399e07a80f704c6082410d4703802208643c3861905ae1c0c6f4801b14d6399c6df4e69991621ea733ce67199a0f7c21b825f0b2a03ec72a8e688e07004410c8787199a186416a830d05ae007400d8a6b1bd20afc25a8703189215dc72a8e9c999b023c20c83de8e07254c20b83df0872023c31280f118920434527894d047a14dc5658c9903c200ec0ad81210e06115c39b889111a21df46408dcc8e071c144174619802208643c384630c32127c24684a50e4e0d1c6668953057e31243814ebd84be05d43418db91a0d1c0e3568235089e014c107812100761c0a75cc837106a3a3e7488a388e071c0c41d8849102e20941c582e316d51c0e1d987030e1223444b186f3077a33ec74c83e514720bda666cc4905de2f0c2bb8e551d1e10646664e8f97860bbc2bb8e5507be10dc04785c91cd51866231801104321e1c4a986191656123c169834719de378c62487871d1e399e1ed826b01f2399a747c48f08c60b4c00d8347057e0f7c0478d871bfa3a3c1be847f01f6097c108803b0e093a3e23e80fb04be36fa6fec4631bf9378e2318b2b0c7610dc3d78eb89b2f378c0174cef85be190c31086231a3615cc68342df882e0b7c1ef8cef1333023c0174619802208643c38953057e26642508c551b2e31243b88d911cc618647464d97802208643c3899908c61284169801b068e365c20a84191d1700bc0ba813301f5365e17783df087210dc04780f10b2a39547474c559d52004410c8b1197ee107c584c3db115a00ba4ccc01112a6118c10c8787057e291c25d82d300360d1c6cf826d1b2e2c2462487711c2226646da8e630b7a30943bb88ff12262a345d24b098c7610dc34b8403082a326401d8c551b5e395c3b8860f0f3a1e6c38789131c5a2c445468b089b5f136c745857e9b2f004410c878712a6291c25d846305a6006c6cf826d068e0afc6cb8c491c2216f43bb877d11fe244c3798ba506e6177475e4d9784321e1c25d8463082e0f7c21c808f01e232640348c6296231c144234b098e0a2102523c46305a23114132808d1b7d1e1e1a08293188a118c13182651c4a05bc2bc40119612365c4c686050022298416b40119b2e2c244c680110c0a0a3447d83410bfe18d431985c90b8e291c10c82d514d60c3424c86ad089e014c676812101ea0f7c10784030f0e00ec6a18df3149e36bc5888bc10f3a25943878a791d312c4616a82bf10662c443234ecf9cde017a3c2c02d0f093b3617a87ea9d9701943eb4dc58272086a6cbcb09148e004416a84ab096212646cb8dc500222c2416a830b05ae006c1498de9131a0864761821d1cde33b41ef8e27882a39aa6cbc01116120b54255830b148e389c0088b0905aa126425884ab061637a45238219131a0a4c16b801d003637740f28c9b01ee03d426f8e951b2e15dc20a81cf005d36ce6ee820a961336cc00884a5091a127c2318a4704320afc393898f1c36006c00e8b090bfe18142e4828f041e00ec6f986ad19da0f7c2018cf91cae183c3ce8707076536ce00884a5091a127c2318a4704321c9c4c78b091b653b1e03382730d553b0e2e4823b0d2d36ce1a384a51c36263c231801b1bba326c24f848d0aee12946d982ef1caa3b0c6cb8e9519993b0e2e385cd0f5e39aa666ce6b0eae08ec3b94a47802233345238e87891a126416a4ccd8022189c2ff8601069a2634443819f0e4d2d362e48620948f086400882bf1d0e0b5c16a84b11d8e3b0c5a687eb199a1fb42218a46969b3b2c418883b0f961f842218b4c9d97177c764c9470e353b0e76180f5089d3b1e5e187fb07ca201a743c2bf043200445e1849f094a118c3938ec312023a1c76349018fce1fd43f487ed12021fc2763c3af0e121c1c379878f06e6177c38d4e878022118c3938219093e12947618bc31d223a1c762c84907ca2082748ce9110753a1e5e182bf0ff60f9440b837305c60e2c3778b6b11fe014c743823b04393b0e00d8ddd19370844105824100992f0e3178bc2943f0a2c6df49d78ef617c2479c77b0e351f06405881d103e1f043ea844911e5227e41d881712ba210a38dc0e90be10dce41d8849104a287c40b40e99c621f92008ce35002101e672985ec80230dcc07480790bfe275c24580110c810cae203892a80230dcc4eb80e9113e)) (q (ReplayFast.packedGroup 6 0x21ac6fa415182a2183c420881510721e74224870f12b50c2e40688331b5a1d2440d4301906a2114408881f1cae1d244ad42f78c5a295216fc25f09bd0866095821b02ae03ea0f0ce570c1d054e095810a82a32b3c4954129811e09aa03ec37706f6122203acd97026a00ba028c16f01f5004600881290526312409482d705be01d416a830d0616006c149821900fa17fc2e4863503c20144079815080fb01d4743807d02520b5c00e82df05aa12c408f84ab003629ac1498de90022086414b8265011e0bda0a8c08302a101f603a812905aa12c425582d7003a006c743801105be08644da811f00f904a603a8011094a386c624807508c61c9c00d84a51c360b7c10c81290bfe171c2e4863500a2054c0f0ce6f0439054e0798ab302a3017c10e412980ea118c3938347003a006c74384a505de386c24f801105be086415f81530aee1dc40f08e1d1b6a395c75c830702520c04047826507be09ac136840302c6054456d4307902220fc514881e86030bdc1368db51c3a395c0948e1908060f6c56d826b02c6054217bc26515120f6c6d58d9683c3333472a8e8a82a7127c231807d80fa172414b8a89193d05462ee84e70e962a32094c449106e3a3c41d407d8c46188420f8acb0af501d600882df04320afc03a82d705aa37a41498a6b003a01f40a885ff0c0a09b409489cb1cf212bc1fe8595023e054c047826b01f2347a0a9c153149e36243e4882f0fbe20e44208e8d02062d4c2a485e10dae31b20a9c5bd0eea3a2c1be83db04d603e460483d88253004403a8293189201f403a84b50022054453582931bd208640a98da10aee04a20a9c07500fa00440a884b50c0a0a4c10c8ebd02a603ec0ab8c9e82a704ac25a415180ea0a4c0088c490432004403a807d02a2054c16b801d05be0b54257811f0616006c53582931bd20afc3b88a35149e396c4cb81e11b261cdc39f86bb0cbe2e9475581f51b85078672e87ca82a72fdc1ed88ad1119054603e807505aa0c341858a6b052637a416f801104320afc25a8151189215dc4458129999a3954017861902ea04a40a981ce82a30a4c62482d7003a006c15f8683149e054430c802d083e20144a681e11352396a0f0c43901e20a5c0f08a89037b08dc0ad415181ee0a5c131407d80ea0b5c00e8a6b052637a416a801105be125424e811f02a2181403e8da1199a0c0475a415180ea0b5c00e82df05aa127408f8495061629ac1498de90022086415f815118922c4475a888b082a36720a8c07500fb0b7c16b801d05aa127408f8a6b0526004410c899b05ed01d60a889570916004403e830b1c360f24666830708c6086462482f71bfa0f2420a83cf0c7610f403a8a7082a3004416f846300fa0c2c1838e1b079205441778ccd05a6007400d82190f8206f41e48ccd079e0a5c5448d971caa165421e807504451f0670d801118920b7c17782d3003a006c3e0415185de054203ec07d12ae123c16983471c36122c231801104320afc62482f71bc6376220dc9af0f650bde34182f71512106c6cb49578022181424782d3068e386c24584630432312417b8da1199a37f4180c41507be097c07d847f08fa395217bcebd04d603ec1ed847d0c4901f6231830100fa0bdc0088e1b05a60d1c00e801b05de0b7c10c8957146b0a5c666826515120f6c6cb84370b2a39524abce1b0022312466682df05a60d1c00e801b05de1f0610c84bb0c32395429b829704c6058c3e0884d102a20e442388410bba112455c84e71aed1f062de87770efa1d343a38e2d10021ffc2ee844908ea38f426442f785be01f41808e1b00220afc62482f7094631546c884330ee237047318e8d0b7a1ddc3ba88ff0f2e2e942a48309947e1f0217bce110b7a1ddc3be88ff0de62e941b985bd0eee23fc50d8bfd1d8a3a44613880a80fb0c04169834705de386c231801100fa05461fe8c1d199a12ec62485771caa186203ec0110bfe0b7c18082d3003601441a38e1b08c6086462481511396128c2ca800f05ee100c1ed8a3504d603e4184807d00a60f643ba8baf1b9a20544278b0310810f662018ea28613091410d42f785de0f7c1be8d8482a3386c0088c490c0a0b7c169801b00a2086415f84bb1b421a0c75e80f304d603ec1ed8121029e054431280830a6e255c2de87770efa23fc379874704e2096c17b8ddb135e1ec2180c01105a2344c23182df00220864180830909422c2415f83d91b22370455e8c490ee2361c70c85bd080633aa70cc3df1b5636160478e8a957b0afc6c8831d07ba2af4135888302c61dc46c38e570b7a1ddc400874d089213421ecccef07b20f6c62482651d7a09aa677c6430c452c2625082d10952118c16f8011043233bc6c2841508322c226c2c3090022361421b4cef882e189429b8abd18920f7c046801f02de098c07d826d024233bc426883b1092210c70c85bc99df201456785bf0eee1df44898747100217745468ddb106d2af673d83dd148f05ec13548ef8ffa1e1e276880085bf004410c82df131a291c4c742df84320b7c18582d508c61e1c1e483cb0b9a083c03786ac8f0f0b7c18582d508c61e1c2e683c514b51e1e10c82df06160b54231878688672134428883b1086205c2de844911dd06f620a843303791e1e1e78e33046601bc10e4619805e04a46cb42df802208643c38953057e186416b82d51bd2) (ReplayFast.packedGroup 6 0x1d1c3bb88010a9227244df8c030c1e0d8c14e82e5161e07ac586445f88be004230cc61312462a4c33a45218efa1d1c3f387ed1b2a1fba06cc07701b2284c4028809100e023427185db17760c360bd826882a30f7c26b826881b3036403b846109c60544290861900360d141a8834b100a1dc46df826d10122c246fa830d07bd2c263b885bd0eee1dd448987970bde36a40f046198a62389462380191b7914862bb877109c612ec7108d3d192e0d141a8834b04da148420181e10f3a1e6c38789130bde38b2290c3df011e0bbc1be861887b3395c30841978e9a131a0a8c77101b201dc0a884a91c42065c298801b068a0d441a5829707b214842018abd83c227e63ce86b98e1e2232290c3df011e09847408b08832f065c0d183d984c6388414c8e571c1a2c0c2de41518ee2138c25d88091cae0544298801b068a0d441a58805159e24ac20183df061a1dc456785bf12561ddc4898d8d1b510c3631d8437078639fa0a8c8091bb2065c0d1826281b301dc230850b09461284290851f0a5a02343b8824702a2100c1ec81ef188a099406c826902ea0a6401784151c1a0c3435c43d988061dc41ec88088d73365c40c4151811a1dc42ce859b09c605446228e25016209940558299087a383421985bd0cb21dd42f686b916e105460a8829916450546046859d0b36099461d80ad087a05422d1c817072b0f9440540b9802211b408a801108da27e4251807701ee02e41ca80f7054e373a1cac011072a09a42d1808d003e0f741a94abb883e307a4fcc077002211b44fc81150c6203dc55783d504d127e6008846d022a128c03b80f713f202e4557839584d2098c04682a9114a007c0ef8565072a16b205cc0f7017201da4fcc0f71b2202e60cf886280ef004403b80b908da073c0f28999110e267c144801f13c70c946244999833e393455e899e83cb165407b84dc839f391c2ff40b9802211b40878077002211b405c85770976073c6d08113110d073e07b83f50c0a0a2414381e5003e0e6c07a83530646073c3d1c2a513c516962f089f88173202403b83fd094202e441c8841102a15242f08d9b1b2502e6251801100ee11b405c80f707fa128408980f5110e17fc30285a30b2a1694144801f06a60c8c0e78299175e1dd435cc7971bf2321c6018e4e839f09ac0e789988173254c08e888680ef01dc05c8c4902f606a4192832709ba044c00f857f011a2e2452341a9989205ec07d832709ba072c2bf40b980ee1dc46ea8851048e213c0d487e3002211b408d87cd0b7a211441e884b0a72112470487770efa244c3a687630e8e28345468abb0992051c23b80a3065e02e20d4c845107a212c29c84491c122604489874d141a2a344738abb0992028c197866f0d661ae43d1826f0e8e1c3c3be87610b7e162c11481a903ad37566c48dd49beb100c4da4dd59baa043c68f4de9811a36126eacdd91ba9378e23680f704d537665c388049bab347c07b82631b9f09ac0548d849b871ac415d4dc19b220c3a68fc01108d90c3e21e830f08752e1e14c8d1e80ef01dc5d58b87005e36de04782a5148d36ae14c853716053676094802e96071dd43cb877d0e8e184455b85b316052e1e2ae8b869b230fcc71f4bab864e156c26d40779756128440c884f107a364403b4d97909e20f46c8c40319392eae03b84030ee212846c88d970ee207bc2018247061a105420c8bab1b9a00bc3ba81a7123e1e5c4b186130776031c36d4d9180ee12846c84d979072205442085491b2728944ae4d918ee2100c1ec4bab8b7a1dd43cb89630c1e15246ea43d987b216f43bb877511fe244c3cb89630802183c3098df71076203c3ec81b90a9a0eec16380c71b220fbc43d8279175536461d885f1009209e443d44018f2e258c30785491bed0c362de87770eea1dfc32d89130f2e1cac307830d0a9220ec407881d146e3a446428b190703342c2f8430d8c26183c0dc88431022207c1f2838119090c2600e840080ef128c25080771b1205464048b2308661dc46e0830910823a342a48150861337045d787750f2e0c2430685490619347e7028bae80ef347c25084a3002234a403b4d89802234a203bcb23053201da591ce0d175e1dd43cb8e01101101de03b8b23100901de757812100ed2c8e5d787750f2e1df43a38e0100ee04843ff89bf061a183459140778436088c122807700e61a0a6c2c19f052d347e00884a309420fcc1fb801f1a3e35de08e846c9a3f35dc3ce88011a3e31b26bbc65b1aee2ebc41c82e31029347e14c8d1e9aef1c3c32d8baf1a2e213a68fcdff1011345e41c89c91081118e27b87fc802300441a6846305ad31560ca860088c7118c008834d0e4e3152675c88718db0f5443b4c559c6a0042604cc4519352c8e6ed8db696230e6472a4b098aee0bbc1be802e9607205c4ad883a957b39441eb8876956716f43bb89131cb10efe4ae82e3077d29ae408881f0cc620d252ac7fd146b17b4514c4f7100505b6143816c936b25f40f049a98cb21c6a4cdc23b1d9d265e6f78e1f103e37bc03c8a8d1d890f264a683c91091255e1bd857c83c70f940f1488d9c0e20021e4c843102e20c41e4882491170f9440f47c1929a1e7439d87fd0f821e343ed47c18f1a2c8c3e2474b90221f143ed89090f651b5e6108e5e8d07345c21c43d99082373c41c43c9888a14ec3a0430d9022))) (q (q (ReplayFast.packedGroup 6 0x2a46192835294db09ec6394a2f802e21e4380885d071e02f421749f3857e27cc0084a218776215c0638037120e0ee21c0cc8507ca28dc5c7838085730ae440049a592462606208885d10f2243e1f78bc70be11b4e166850108ad0ae615c87fe84fb195436985e10c1e184c2a68af504f922ee1fa86371a550ae603b88d305721ef245ac5e10c1e1e6c3a689130f3a1cec4fe8c5f0f3226dc45d8339031a028c1ae8b07179d13063bb877d0eea1ce448987470f2e317c3cc8a41136e272464584c118050ae615c85a58a92169215cc981149e16f43be87750e8e1e5c15c89be8dbb1ce44898c7a8573272460185490bc2032c1b1874d0246009c36e86e1053e07ac1278b0d057222d2469c0770ff9225e1a780108ea708a428387530eaa19bc02489a504051fce066864b814a03c22bfc9c906c626fc2df87770eea1ce44968797139e26ec60180cb036a0bf40138b391919134641b89bf107d0a5669e8ddd192d065e3f685490fdd05163e88c95100d01de03b8808812f0b04662407788be025c0cb851308da043c22f8097032e144c236814500ee045475f4197900a025c22f8295032e046c64b828d122e11b21f4c8870c09065e4be8295028a395c03b8df3012e131420187ff100211241f484e3122e149c23083fb051a31041088225014e0f7c2e2831d032e1dda1f4c077028a37cc1ec8801098a12ec14a8e57012e117c1f488fb07f217fc320839b06a60c743ff85bd08921ddc3be874d0e8e131c26889c9030a06c4370824f1b8605a214ac57f028a20043ff844909521fe472b82948aff051403b8ebe87d318145b283f50c8101de0a2809700ee138c28989170a4e118472b808d07f60a245b2857f123609a414c8de502c619043e1802f082a0f7c18e83e9107221042f08c030c9613321f4cdc707d11f0e015841914a115fe04b8077122e0a2404681450a26395c2bf84a904ca0a6470683e90b66178441a8811052b0a542de43e992fa0fa41ec457f812e01dc48b8289011a05142898e5709c615fc41c88410bc21124134826502c60a642648c030c971d443cf457f970e09921f4c29904c9051604b845f0a3a34a40a243358b7a1dd43cb832b898a079620387fa828b025c0a2851d00ee128c22f81e51be62c9c3f987ed0fde1fa456785490655079628e846d03ca17fc5b2819f110d025e04b880886630fbc1f68666812f025c402413f87d234a206cc9130e9a0cc45464097827e03646f3809708be0cd4118864b0afe16f2325c11b0c9611b22bfc77d0e8e1ddc489811b192e09b4254845f1c5a2a442f743358afe04fc06c809709760cd42de46199c92137219ac2f31bce201c5aa87750f2e117c308860f05360a74401833509c634a219ac77712261df43b187750f2e28f42c48367066a109c4328bd88aff03643f243e988c20fa21c2c44b08e904fe06c8097027e1f0c2548e15070a385475d8de71c761ddc3ba861912260a6c14e891f138a19cc5108c3e870b379c2548ebb08be1fb43dd87cf0a8208a474485bf0eea1e5c30880cb070904ce07c81331c950e1675d87ed0a821eec3e782290b7e1dd43cb86110efa1d8c3bb8913029a15fc2718a8b147a162c1f681d3070915fe23680f709ba137c193857f0f93069c36d47c38b7a036404b84bb0f8604ec6f3845f0eee244c3e4810f08da138c40acc950fa11f263ba87971076205c4248541029a2eea30cc7750f2e184430c81e716cd148649689130a411f0e09d8de70fce16f43f887ed0a821df43ba87470f2e184430780cb05c6103c23d86cf836a193a30cc7750f2e18445b38b2104b71ddc489865b04e632542718618827f036404b813f095209242de84a908be1ddc3be89130e8e096c7168c950d87138c33ac10f08d9148664a88d309c6225a124c7e70fda1fc461387ee827f395c6f38ebb1c2a385c09f80650fb2385471d87771abe2c3c4898249151904fe70b8ebb09ce395c3f687bb0f9e112411485bf0f5a24ac3bb877d1abe244c3a380cb151a28342a583350709025e06c845f0a42142c04b8d2910a21fdc251850b08be1f8c0f3827308da213c3e687e3045203f448740978a42142c22f8d2901b2379c290850b0942128c2c1845f012e213409f88148723195c3808390827f1f7c3f981e704e61f2441c84bf08a2049c30c86c10e1e0b8c36186750fbe1fcc0f382730c2211ec3cd813f12261b341028e43172e2a2c050833d0a091b0e360889711a51866367879d04a218440b18a2e812f0364290850b0942128c22f8de7161216f43bb8775122624b43668797012e20ec3e187d904e6282409382290c322c0a04bc5bd0eea1e5c3bb86cd12262c8c3e587bf0f7209cc50481e7029a2eec29b84dd02c62dc412b860d1726025c3618a6c97770b8c3be8747160611ec14d829d0c9d2c8e2de867516452dc613981e704a12c8e58181270fa12c263fa87e70fda1eec3e78675045216fc3ba8797029a258c3be874705c6284455b892b08f6032460246758a6e1d6a1c8c2f905f60ccc1c846178822185a290c809094210cc06c8def0942148441c8841102a1fcc2a484491c1a25743a1874712261d343cf814d06621fcc4eb8a8b067a13d433a433184ea09dc125833115e914862de84a109461df43a385210f861f146ca87be8a43128429087fe8ceb0fbc57a45219bde14843ba87970efa) (ReplayFast.packedGroup 6 0x54603b815103ba07d44178207109907d603b8099095e05440ee8771086607d41618a251b5907d63b88a4f05c2203c41a84ed0b7a27643bb87750e72244c3cb82c904aa29044db80a304fa07d435d42e18ee20b8417185bd0efa1d1c4e4880085c320442a4860f116a382a12ac50313b2063454541dd900a12fc0a88077013212bc2c181dd04aa0b821adc1e710cd0b86407882910761f642ed85bd0eee1df43ba88ff12261bcc3cb83b514da183c30981b9058e199c3ac855506ca0d6c6724255895e095464e880c84ab12fc257858308860b8440b82550fc20b2c4ef81050cee0e72170c4af0b7a1ddc3ba87f911fe176c22182cb13be1f4435d81f90765077640380770ffa1ffc0ee8de703de0544221868305c20e7c2de87770eea1dfc32d87970e56184c59189130e72110c4d58503070223a43f4439f8d0607746f38151073e257400f809312fa110c1708613088616f43bb8739164626ac2818af50fc925764be817f1bce110c17086130fca16f43bb8913164623a657a83ef04ee275a341c099095e1fe21cfc39f1809077625f8077013212bc2c181dd107620c440b825508860b2c4ef85bd031e1ddc47f888f0cef3a7c19e8b1283bb02640ee81510bb616f43ba87970c1e184c29b82990cee307a0a8c151100914060da861083bb14440ee44c18efa1dd43a38797137e272460181b506c6032c32742d98a0609d45454153822e325a0a8c15100ee0264257815304b720a4161880d105616f43be874712b909564c38a2e82a705443b88077149e026425785bd0eee1df43ba82550e721d1c3cb883b1086205c51789bf1392300c16589bb09e2054a12ac7770e72095427689ab0982203a12ac7770e721b4c3ba87970efa1d1c48988ff106a204464589df1356063c4d24153836a3a7c17e415188060264257807702a6138c2cd859d0a222a6c0a8883104b616f4511881a82a3054c2878a9b0a2216742cd84e302a2379c03b8099095e100c16c825b0b7a1ddc39c891304aa17b42d183e511d2207212dcd911641054e0a880770a021fac4188099095e20344148de7027616f40a987d703ce103c12d860d1775054e28081530806026403b86831b4d14060a98011013212bc28082549247079c35d4255902e20ec22189df0b7a1ddc39c8a2f031e23fc16584bf0b0609544128ad71d3e2c4a12ac8171076110c4ef818f097e160c12a839d003e0cf40498b128a0316f40a881531bce0264257813b0eee1df43ba89130e8e1e5c59c89230a023a9c1f28777122620745bb81e7076a2c2412d45018be228f40c885009247004412a801f01261dd43cb877d0e8e1ddc491898103ce1aec22187fe9303244c47f87390fb226043e949238eea1e5c3be87470eee244c3e787ed076a2c8c64587230cce2c2405b89230ce52ce60a98099167212bc0f787770276101c5bb472397561c8c0174b778e722074405844316460b2c4d588cd0a06041c3508e9f0cdd2ce620186839b22004412a801f095e1a0c2ca8597164310dc21e80ef079d1a0e5d5810d095e39cc0758683079e012c64c4a9585961fe24c0c2cb08862c8c645840f18c2331c0c789808e47157473945018be228f42808a95081610343918a0904ee39a43ec4a958fd228243ea47238f9e1c8c3f64153813205c40a9439d98e2205a0a8c40300ee0264257839d09c62a6c04685bd0eee1ce44898151145e20c20a8c4e3147a2a2c1f0826d02a128be41d881711d30b2c6634753811a36440a88725815a10f2391ca951cd10e761ce85bd0eea1e5c6d4817b09ba137c29b83dd156e0a641354677803635fa25cc3ad064a137a1d6cd7b003d0e760088255013212bc1ce801f011a16f40bd8a471b5613721cec17302a50a061e98e5084ab0e7c59c41dd8502077412a42b9803e0234186425582e6045c0d24207907221042a485db116a183c3928d1683ff1544173847481330264402416b8e721b345c8866f10f21acc42e80c502d6095204cc7ff164201dc15c84b90cee02643fe40bd964e1faa04cc7bd16061434008820705e602f43fd85b50886143425f85830b7a1ddc3be877f0e7223fc49687470e562b5c0ff83e1013210a42a8835708e907fe2f485831442110c56787d103fe040c5bb875318c102661f08887076210ac214817f013102f610382f30b7a1dd43cb860f0aa616f43bb877f0e7224b439580bc840f1434192839d07f20d4a05ec94f088614342c187fb017a0f841f183e7144228bc3918101032223a41d68acf040e1f4205ec42b085202f433986fd071e0b3419b845696cf2d9c54b8d82944323ec302467780ee1ff433b87bc8ea70b143a946858dfa0e3a33bcb21144208b422185bd0eee1df43ba87470f2e258c09188070bb6253c30983bb018e1b8433b80370d0a016a510cb211442176c4034a218b7e1df43a3812308861dd44b187971442184a60fcc4516cf0994131808d16cd2c8615c8b2116060792590cb210ffd3016287801116712c863de85bd1642234a091c1230aa632025ecc2cd1c522e1e19e8456934b2c244d24b6782e6007a59cc50f064a0fcc1a94b2392261ce42808cc7067228f2590c8070bb61dd43cb87770e722e44584892308861b4c3be87471916244c47f89809613110c3bb87390da61dd43cb877d0e8e322c48988ff0c1a11d41b185db13012c0e1fa863718ed)) (q (ReplayFast.packedGroup 6 0x141e40a87e4874f156430f436380260a9c5fb435980260d642cd8362870317d42f785df1d4d0d8e2ac8cb90c422aec67a435980262eac39184210577337c5fb42b5803e078619284da83bb08cc10641bd888616f43bb877d0f02276439c8763020a331c01e82cd03d221e400b86e10d6e179c04c81d70b1e0e0c0438059007102663a387630a8632040d5858a80ef010443840139012004c469403d888600f2021c86107f62214301403d919621c422b4013900a1ffc03b8099096a12cc17981dd037a010c271803d1cae0d6415a83630b7a395c09d82bb00260f9c0f043639cae15541ac42b5813201dc25981dd037a12d41798043007a395c1ac84e3027610942aa85bd00271df415a87630e8e004c2c58589128a25040d58357071a1a8c37e43598886141a01ec077013212d425982f30702077402184e30276218404987d1007a16f415dc5410eee1df415a87390ec61d1c4658cc70b162d744a08105035621ba01ec099070207740de804309c61f4422187b5134e1ddc39c8cc709c61ed44ec8105134e1ddc496822b10c2024c2f4860b059a21c4123866f007a1b5413f42b58a821ddc3be87390ec61d1c4658cc70b122514082833306ae2de20f0c6771cae1f743ea87db0bc216f43bb877d0eea1ce43a68c930ec61d1c3cb89bb1896162c4a281e118062f145e78b9d0dee0aea021c1bd03ba0e0403b8099074e293c72b8363008620dc3ec87b1106a08ac2f084e50b7e30cc3d6892b0eee0ccc1ac874d18961b845e782b503d22b4a021ce570a0e1814136857f0aaa1ddc3be877511fe24b43a38797128a25043d5822b007a010c4d785b5058a2f0460d83d88aff16fc11587aa8aab395c2bf45078fba1f6c2f084e513b216f407e87770efa1d343a388c11282058c457436381320e9c03b8a4f037a07741c084b507c20fe41fa85551cae04ec283860b0d0616f43be87750e8e1e5c4a283631281141e68885068d0716f43bb877d0eea1ce447f874d0e8e1e5c4a2894113421ecc2f089b311820b846018b6f058a06bc5ed457f8f6a20fc11589a70bc21df449587470afd19de4d087aa8a0f190430043a780ee0264259838103ba06f400883a70a0d0d8e1b186768a0f1a0c2838da08d0718141368d110f561f443f281e7008519de3e785bd0bc6289a305c7dd0f6a1fc411585e303ce215a1d3c1bd03ba16f43bb83e10f561f4447f89ac873f330c1d3836f09b50d8e1b187d50f9e10342f1839e8b4b0fe468886008b3b178c26b8afc8aab20d42f08c871369143e0b188c089af178c57041bd900a026426b81bd10061fec653880089af1ffc04c81bd1006135c2728800866b1d3446041bd837a20120e8c3f90bfd06f62d281bd09c61ffc03b8099096612d42ce85bd0a82002c3be87630e8e162c4a0823703a106f604c81bd0c820cd42ff8380837b16942878077013212cc1e185a50aaa0cd425a800b03ba0e0400885071a221ffc0de828f01de02bc11b8082837b16f40cd819f0efa1d1c4a081210379169604c88028aab0cd41c080990aaa1904301459d81fa1ffc22189d88aab0cd41c0809910061814287c4e30ffe135e03b809909660f0c25a800b0b7a15043bb877d0e721d8c3a3858906fe110c2a089f312690d964308604866b0e0403b8099096612d4443833506ca066c11b800b02b6200c3ff812110d225021b2c09907020fd432083fb15310cd604c838107ea190444383fb033e2a620eec805070201dc04c84b506ca190426081dd0c060a146f9833486cb0e0403b8099096612d41b282311a75053e00d8a21051a082c108814f014e0f7c26b80fa86cb15542878a4f0b3a23ec44b88fb0736002c1e183f5062616941a985f9157e0d922d2c32305e116761fa860509c6322464b450f87ea2184008850f0c0915561e1823d009603bc551450f87ea30d447d85f90a0f0e6c54844c199e630d225cc17b1b4907f627b83e50b7a35d43bb88ff12260ec40fe85f487030e04404443383f2116a200c2f510410e7e3678610873b05ec07d43818ffe026403b8df086cb0fcc1cd843686b735a4322427d8a1e278a12dc0f70971026604c880884ab06ec2d641c58b3a1c944944195838a09920a8c01106a502664028195013212bc03b825b0ffe026409d81510b7a1dd43cb84c105c105461ad819506ca37cc03b8099095e054413e8a4f13be16f43bb87750e7226ac0c7840109c617a42c189bd04aa207a1adc19506ca37cc03b8099095e054440885a5149e081c3f388bb06b61f4a1b2c7ff02a201dc04c84af032a0d941c085a5149e17a42c189df0b7a1ddc3bf87390e5626ac0c783fd103e2c642838d730eaa0f9c33743818b4a20421b2c15100ee0264257819504fa293c257813b0b060d941fe85bd09821ddc39c85e9103e277c4d5818f04ab09541f383e316250d961038637186d09f61f083f50b7a1df43a38dad0eea1e5c3bb827d04aa0b846b9881085c31784541427d9ae6203a12acc71040d0656402819501321ffc25785bd0eea258c0fac9a30ff10656402807702a202640ca87fc83bb221c1fc81dc832b06545818c86832b16f43be8747095e2c0c10381950c1628620cac443160616f43bb850d03ea17fc30286e10b2a1e0c26e8325032a288400f8289080e1fa40f387d4840f101c40541f58a1a221c1e9878318aa137a0eec8fb02a5) (ReplayFast.packedGroup 6 0x12d4289814f07ea30720a7c04f0172033425a85130026117c23680f709be0c9426e85710a0e12ec66183dd07a60bc44cf85ff126a067c30d801f005e02b469940cd809e033422f85130ce9033602780b9002612cc0a7862b07ea0c3c5e580cd07be134c60e414f8026053c2b8856f009e0784260861b0462136469d41e18026013c0a7815302ef15bc0bb886109a60f7c04580a91d06186c30141778ae215bc2ff86050c3629840178eb10431054e44383d30a3639c20a7c013009e02e4312815302ee0784430810d029d07860f08a20837b0ce45c34177827612fc2f48609055e05dc27188610126200c3fe87ff0ff606f43e8417789ba141c0bb4153910e0f4c39641258fae1f6408388ca816b221c2fd8152809f201c05c8249024a013c05a8def01d616f43bb891300f20f84148c291196a39ac3ab82958466017a148c37507be045436b40b5824a02e405a804f08be1f945678baf0eee244c2908ce9102909261ac80b9016a12ec0278def0026189420e85bd055a1ddc489874d00f20f84400880309ce1ffc0178769063a0c1205ac1250172013c25480b5109220ec40b8c27108502d605c804f024a12a422f80b482331b5c56583df06ea15ea05ac249016a046c14a846c816b1b0c05a40eb805600a42bd40b58d721e3c40a404f802622542b88359024a02e408c84bb0aaa117c01780b508da045402740b59426134c1fb88b4809f11b407b811301ea137c6c8832507ba007c0758dc10c360a4405a806d009d225600983590172046425d88950aab15bc19381571b220c12283c56f1551046609284a906b2117c00981191b221554283883b102e16f4171877d0e8e225429b847b0242043c07d84d508d9141e0098359024a117c08c8d910aaa141c2b8802f021e11b450984d3116b022c1ef4507824a117c3ad84610eb6145469e85bd0eee244c3ad84e30a0d155622f802b0ade0c9c3ad83df09c6118436b8554912f1124392435991d222d405c801306b232d467743598172225c25d88e91bde22d429b812508be0dbc1bc89350b7a1ddc3be87750e8e258c1ac884910761fd441287cb108627dc6ed84490a960484370872503d61f8448382330812281c10f43598e9a244c6f7853708be0d647628ea71d22182c5468449161e139c69343598bda138c236811506b1225e09284a911d237bc22f80b90b7a1ddc3be89130e8e38b42d18896926b0f3469248e9916a004c2b8856f017200bc1578cee91a7138c50984d30bda022c1f083de8233046459748b58172292c00945a39d8a168c7488ab90c15225e2f684e308da046c1ac43ab864e136c28a83ab05de1d923b4c44915610d6671c8e371d09055e193872c824b02e400984b50276055c1ac883b1062110c30f85bd0eee1df439c874d17b204921acc013017212cc0ab8359112e1da4015856f06ea37bc4a685bd0eee244c2f683e1061e36e4457c0a51cc9225e00981570c3d0d660ab80b9096a04ec0098359109220ec41888250b7a1ddc3be87390e9a1d8c5258537165204963b4883108861d1c29b8c8110920d542b78def129a210c5da8099024a131a3b4c623039a33d2314c3270ed10d660ab80130c46187c0e685bd0eee33dc489857e82af004c3148359017212d43ff8157112a32d42bd80291d05225620e8cdd0c49055e009862906b202e425a88950c36055c2de44d9805e017463141578efa1d1c0ab87fc82e3306420941578ae214dc6408121005e086c631815701f613640b88d911cdd225600983590ea9222e06880db01011d5666f86248da306345e646a9906e20a43f68e9109ee177c2f64359817212d409d835506b2293c6f7894d0eaa14dc2de87770efa1ce43a687470da2212441d883110862ed4137809917b2312c092cbcf024a1aa437d46d1817212d41ac80130eaa0dd430d802d00561b44732801902fa08623aac013017212cc314839706b225346f78a4f11161b443aa8305872e00ac1be8db91cca0c1405284389117212441d8831108616f429c87770efa1d343a38c4b13ee0c7444a4755863a16f43bb87ff0e9a2004263853910051b461f08ab28c5302e43214359805602e4009856f064e0d641b187688b37177c368436380360d447324359864e004c2b784da839f26b43f040b9900a0d64009875506c610842678013039e166c05c41cf8a3a073a1b1c3630ea9073e31481ce8eab004c3aa8421083e100c2de877512c60eec0298cdd0ead1d561ac845f00261d5428e89cb139a221c442c19f08d91d56009875517ed033606680a501211d560098755100e0d6422f859b0b2a1d6c6f7888506b2166c6c4488586b2004c31885bd0eee128c22f8acf13523a9c29083e50fa921be2ef8b708f63221c2928c38874f18a41d347ad95362eaa1acc35910091d662b386208eab0abc1568abb005d1c962f289228e4708a439944cf854e35121b0c7770e72244c3a68801100e1ff42ee8a410f3226dc2768c5f067209b4051818d04c6199c0b186f509920d84267460b9116210a1acc01306b2182c20f84210dfb00bc367c2ad17d91a8e4d188288d07248c3e9460b8026182c15d45e79052256c40643598026182c1ac841705772aec15d435986b2179a33bc56719e9182e1ac80130c5218c42f3c5bd0eee244c403857f9cb2368c4458d030ff5156615488828aab16f440387771226))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0e02780670982172406dc4c1029e036c28c88610bf2310410680f5009630ba0a7c6331ae2221c696406780ce1ffa04bc71b0d721e3a033c14f009e19fc252879f094e0b0c04b862f0d36201c317861f0a6e12d43d38def0fa21f940f380670f7e1ed43e2406784e6079c3fc806705c633043d94097900e1f940a7804f0cfe129425380970f7a013c0a782c30cfe1e7c3e882730bbe200c22f879910b217241d585370ae215bc01780b7185e03d423684e31426234c53b80930f221fec0ea876316852166027823b075615c430d856f0f8f087402e802e8757013c25286250756337a3ccc7990c451e7e0a782c3009e1e7c33f47b588921d1225ac4b50fb91e7e3e887e5094e1cf60328808896b1fc43e38813096a1ed233fc2c3029e2162085c537021619fc41687eb101a1f5c2ef82e303ce3304720882a8cff14dc33f84f70f3e1cf233fc4430fe2204c3ee85df1432079c33f4859900e1ff440187e509ee20542ef878f08860864371479f89ee110c40a85df0f1e1e2439d8a310d051b763f885df0db91ba640186e90ff91d7e75d884a8d8721f4419467590123aec709867505ea3b2a085c8491062042c40b45a3909220c440b88510a82042a0e7c1cf0f6d14d61a8853481d703ac312433f9cae14e442242c3809e1b0c22f8235022a11b46d98c40812f025c40087f90ebe1fea04bcdef0fe220fc3e388131d8a33ec410844900f21e3c38389650e1e1b8c5fe89a311c211e40f58096840f0da419f83a481b337bc70e8e57072a0c1c27383bf00a6081c2248e571bde036416143bf91b21ab409082991c4609ba06cc0d9141a1e3c4b28a1081b3112472b85a3077e1d0c3a3840f01b21e7c6014395984a2b6a103c207072a27fa09fc45f046a04fa396c2cb10311b0e361880682170b2c50c8cd10e8613ec27c810a8d871b0c0a788590a560044444872d0ff922561e089329113013c5e1862f0c3e03ac65a88b906de222411f88a71a75222625b8d410782349243ec819059637aa42cc7fd0d86013c39687a7978618bc3ccce410c3d1cf666987e68e5b1ba40a7880285771ab402982ba8ddf1a6c69d46758cea1fda374c2f51011036e09988d9089e036c5c482b08d871b0c4034373904a110c424881705960b8c1c58cb706e6291420284090dde1bb439c88d1119a115c50c818f17411b4e11a8cdf0d5a113c73580f500ba296a361c14f009e1b0c25886d30fce1fac16589008da71ff411f85df0da61b764098ec50596251c51a46c38fca1ff4027814f046a177c36186d38ff61a8e1f28a350f1e1cec38386a28d87110c2ef87c71d8a208451a878f0f121cec3838b910da62ff41d882c500760d6c107820d0cce04446ee8093003d1a8e49083b101fa26e233acecd0fe11556416882b1036368c4b58ca082d708d46a082c8829f1ffc027814f12d220240b58806896b079c763416b809e127c0b587fc80cf019c355416b809e053c25a89691bce19d43f284ab0ff2110c31c84bf095a0b8c46e869b0aaa05ac3de469b878a25ca33ac04f096a17ae31c8521926608d41e282c98a42296a0b5c2cb0886301c37786ed0e7223fc46889630592115c1d78a190246268c1f785eb0c1a05aa2aac7a70f4a079c5af452785960834105803b01fa252a290c0f5185d12d602784ab096a1fe43fd84ef87ca13a225ac04f093e053c4b48de7095620343f5881b1b46369c351871112ca244c394879d146e2e3a230c8010a92271a161c95b0e8e1e7c73b42918dba1d0c3cd89bf1806048414c844e829f0b0c027849f0956053c414881d106a203c41d84ed0596340c42c878c829f0b0c403804f093e053c25584611022206440683950522081c4fe4461949e118441981d11b4e2c02230c2cb08c212d440f860b09d3101c44444b589da152466844619b621cf445542c38ffe013c24f814f0956109452782c310a2210c40b883105c637ec165896108ea13bc2788743021723fc08542c38ff21ff440082cb0f321cdc46882e31392202215dc6e91405042e1d7810b07650a464088549103107461618832829f013c31682ba824b149c0e8410b81422f7a066c4e90ccd0246095810b1a6e348a03bc04900ed013e40280b9009e0334048845f024a03ac0a78887052212d20a7c529022611b2092c04f002602e406681170122117c30f84b50a42049425d8d29122e118429385f9029e08441ef8a510096330c1b889348a43221c2fb8d76896b03342de87750fca1ffc40084490e4a1f42259c837107e225c3ee43598fa227c43d5431d86ea0ca20a7c605122e11840a7421983ce1f420a7c0a70421046608d8bee822f18ac1fa8bcb01d627443118c21043232d2048c0b9096a03340278013022e024429b80eb029e043408c421986ea0f7a0a7c5bd0eee1d343ba8a4f0fca200439285e506b21f5c4608c65025621f2048c117012204961248231021a04ac69c40918b7a1ddc3a680910fca0f7c18e82190b7a1dd452787251001045e09d83e1110e0fec0bf8125022e0a2c6cf41259c5616f43bb87390eea293c3f288010bca0d640a787d7058a1394092835b0d35053e2de877711fe053a1acc7250fb90c164018c650ff902460f08c21012229bc302414f90061ff40a7880084930ab431242198fae1f6c61587dd0bca312a0f0c2af0c49053e5858c64819b013c05c8013019a) (ReplayFast.packedGroup 6 0x310a00ac015100d019e1e2831c802b00540278067046a08660a082c880cf1f9410c804f002a050403387d110120194277c2391a7505061e281408433019c00a804f178618bc30f85cf039a0f0415787ff0fca200c3fc87d1005e177c17181e70ade33044004097887a192c1ef4067802a019c0278097043211843ff877b0fca1fe43e888091002079c22485490e891186285840188ce13bc234431d8486176210cc6391815025e31c86751785005640387ff009e025c00a82190c7e324210cc04f00ce025c07580150ff6013c1f2877b18d6118440440eb8a16031608a8468812f0054075804f012e2c9c20080eb002a0c7404bc7e91d4e1fdc47984070f1e25946e5401581d6019c02786770fca1fec027806701d61ba41f2821900c2177c1f2871b0f261cac3c789650e0e1e243c88e31009e025c25f83e508a22ff415f84671426024c375801505c6268c1c58979080a10243518430802b1b2c1f285df0fa61a0c0f38b6f0896194400186530d261b9c35982cf002a0ccc75b80ff018a0222375cbfd07ca1f744098cfb16de268c16083bd08122bb204bc5df07ca025a10cc04f00ce03ac1e585d5044a08643e846e9948618b436ecadf079508662ef82188d47150c5d14677822a231a277ce1b175903ae02780eb070203ac232c23505910e061e38ca281d703ac02787e5164e0e04200c63f189d0e06075831d80ce013c138c7fb0ef60f94138850b08ce0afc764427187ca372427740eb8fca19dc033804f0bbe0c747188ca901d609c407a8c2f1a7e1e642e5894905a211941cf850718a509c62358469057e138c764838107ca1e3c383827081d7013c4cb878f0e0e100415f846b08ce0684298834506a20d8c6f080ea88032ff4138431d846a1bac16442198de22c14764410b84861baa033c8070ffe0c7410c8067021618bc374410b84321ba40278c9100ce10945e1810b0c3d0c763ff80670782086402786a30c5e10042ea421980ce0c7431c804f046a08e411d82190fd61f3c3dd87a906e6302c3f342198ffa019c31c804f0b9e0c7403383c1046a08ec11282190fa11a8e02785ce86e7089c484431d80ce013c31c85d08433079c71887ab17a61fe2033c067100d07e641d83c706e5019e0fc82350ffa1fec0fc804f0baa019c10c83c707ca0c743f68837101e177c51d431d87ca1b740bb87e70bbe1a8a10cc2c903f31fec3ff8cc900ce333c03383e50e361e3c383873b063a08643f887eb0f9e24840fc83b0863b0f9418e406780ce19de31686230ceb2aec33b88b6880308d411c86748123209440d881d0802209a033c0910ff61ffc033880689af135c3cd406780ce0f943fe844309de1f92033c7ff100e013c2ea806705911ae607a8a5a80cf0f1c0338808814f029c02645fd91320832277c8091bce1f440f38807063b19c438d40b58ba2024611a82391c1d019e3fc84ef0ff9013e033804f016a024424f85fd0c4e04945b2862310da17fc2898917063a32d40548db88bfb013c04880b500ce189c5b2845f110e17f444240918d7202d404886ee82ef0b8c1c58a448123013c25680670c4e21b404885ff0c0629840d181770a5d024602780670c4e188c157886d039a221c048888707f607344308aaa8ddf02d4033804f10da189c37784b70c460abc57288b9001a1e7c65a837506de13a44c687a70b9a0c4a35ac1e70bca1ff435a87bc8f4f1f94033804f016a21b429b86270d721bbc25b8ae50f3e188c65a837509d2293c3ff83e1185e048423b874311fe1f440f383b10dc2011c476479f9c82188a377c067009e02d4376c6270c46228c66f46b9816a019c02786270c4621b40a784c1196a0dd427483f9061623ec64b8067009e02d4313814f098221b43118cb506ea13a41858d4118d113a631386230bfe29bc1d5430b87f2221c47d81a10c0102d60278067016a0c2c31a83f513a204942ff8513122e0c3e05480ad14a20f7c1b4843c8617019c02780b50603129c0cb8e0e838b2d9409288fa832f117c11a8115194a352c236804b122d052e3f8884b106e20b42f18443032d02d60278067016a08e418587fd009e02d4258823902961ffc22187131032209c17182cb071628745b586ed00a623444b389c0816b052c2c180b5009e019c25b8e0f0c6a0fd44e8830f120a17fa0a5c0b5009e019c0a584b1095a08e441687dd061620dc22187f11096178c0f38197984a33ec4f7414b8ffe013c0a584ab1005052e033804f096e18cc0cb814b07ea07142ff4197809e019c25b8633016a02f42218e0306022c9c1f087e70fd231dc1718407032e28aa19fc7e310322d3c3e643019c062c9c3f384e90fd102d605a87fe83cb18d41fa89d10bfe23ec1a2834b0f5e0d8a05ac04f03ca08fc2588067029e1ae405a8301061718d43774301867e293c185830109ca1c4c40c8741104d02d635c81e50ffa019c02784c1016a08fc258879f0886130431a8819104e0b2c171838b16d6149c02988fb051a1ab419283aa8f3f130431a87138a821fe43fd874914311ae60f2804f047e12c4033814f105a110c0278067029e204c67d8527057623ec14683f907560c941a1863507290eae6f08e648587068410541e58586013c033814f096e19fc0f283aa8cff18d444a44b594f2207a0f2cdf3101220040f2832b077e1e7402987128757013c033814f1005)) (q (ReplayFast.packedGroup 6 0x127c11a831c838b07143ff42bb8f3a25944f28a78838b005406981c50f9e1fa415d87f108c21e143fb8a5f0a82113c356812100a6335c53c4461846a005420f8421095600ba15dc2350fd2053c3fa8ea70f4e1e143fb8a5f0d5a014c53c871111fe244c33a41c581a60aec0e280150f0a297c3e886ad00a6100c1dd89650f3a2e0c40441c585760054230841f0842189c3e884d7038a05aa26bc6271922174c66e84d888c30054210841f08c21f84017823509570ab45cc4461802a108420f84030fa21fec11a85df07ca00bc15686ad00a60eec388839f91fe244c4f685fc8703187465f802e857700541c0878514be1f442278235073e1fe417182ba873f12ac2ea83c70d710e063d38014860f177c6c6414b989626ec18f40d3900a01960a580d3060e01943f2427187ea18d428985fe80cb105c201806507ea18d42ff84610ffe16cc221844904e20e0426b8513073d135e22185b3105a28544064461862a31dc52743818c6a0f045a342719066144c42240658ffe100c20b85b3082a110c2248271070220245c180650ffa1e7425389651a5e2e0c3cd891303de205427184671c3636bc1cfc83f142a20421c0c7fd093e118440042718806105c20a841904e220245c180650f3612c44898381100e07bc40a84e314ad09c6224838104e2142c400427184e200ba1c0c4430ff90c1e3ff87e50296034c20b8403060e18d41fa85ff073e135c5ab838089af18d42718b570782079c35d87370f66173c25287fd13ea1ef21cfc63507ea180c0f785ff03460a3c05681e70a1a37cc1cf85b90e2e07d21cfc3c111390c1e0a580d3082e105420c8403060d0e060f389ef05c633ec2ce8818860f079c0f788070bbe16e435d87170f12268c40a802f09c61fe426b82718c7212ac1d0898281a7052c1c087ff0fca18840f78271164e16cc224844308061aac1cf80d30b96129c20083071089172e41985cb10590e7e0f78b2710121ff440184a7142a1fe41cf88008d57110c20186ab100d09c6310844303de09c418a863318a202f2138c1ef164e12b40f787fd04e2201a310c421083e1ad43138449088600bc40087fd0a2615c45c486208d6b100c3f2880708861aae3fd85b303de0f9438d80ff0f1e1c1c4b28ae70771198e2d78a590b510e061c087fe89df18b43ac43818fca1bf41c084ee89af135c40440d3878e002c2588acd084603740698a8689af135c5c144ef9012200c2a084ee8703052c37e838108061aac40387fb1006189c35a8ad90ff20b8c3318a2b07c214e42ff851310011ad63fe8cb715ca1fe2355c14b0702108420f86fd100e189c35a8b6504da189c0f387ab005e174c65c87bd10021af435546b58c4e200c01785d319721ad440045d384721ecc1e585d28f6712c462746fd8fca0e0437e81ef100e2c9c3d7c63318a11bf60a583810842107c37e8806862b127c18a438187021f923d3c41f084218b459a802e87030e043fd459d8a8216723cfcad70f3221e458e8b3a8f3313ec08288ca8e8b27143a244d99aa613623c9c5cd1d851d4e212807a807307a401c47498032287a3a2c5df187d1d066668e948e1718244e346f180321d4a377c771191d01e65608078824f182409346ed85ce237206ac0d51bd900060f780008a9711242a545598ae21562365c1e71ce919c62ef895889d3105c5e5432d865a2f3a218c1a318750e060f383e50bbe19c450440e7935a10a4218840901cd07965ae82ce82b3144c234414b802a201206dc40705c102d642b8804802b056400a80b5009e036c31a83f503ca27442ff8a6110c202a405685cf07be10f41e083270749036e0ac8015016a13a43768381009e10040a586cb0482036a365c159002a02d427486ed0702013c20084650297052c3ff85cb8a821c4c6d3880d0fae28543f585b30b39052e0a587dc8803144c2004381809e172c1c084650b97005405a8159009e1b2c654839f8a26119c168839f0a26119c16888f908d203d46178d3f0b9603dc18c895106f20bc2365c6ed02b21ffc40187fd0fca150422187d109df1fec203859c8657144c06240b589de005405a863502b213a4027823b0baa0f1c4048e5706560c7452786ef1052207441b88350d96203a377c7fb111a1d243fc432b8fca02d400a86350dda13a41958dc90ffd0cae6f9832b09ae1f42376c4e910111bae2fc8a9d11f513be23284e9002a02d431a84ef1c1d1ba608e846882971fc40f3814a82ef05dc425430f8ff6200436587f8816b13a400a804f016a0fd40f289d10bfe068c530830f051d05de419883d104e05dc40c46cb89ca1d020acc4e9002a18cc0a7815918ee0fd46288e0e82b300540a7863302b20fd44e885ff14c20e8e49480ad015210f41cc8a5082b300540278159062b18cc365415989d20054319804f15be05641fd8887125218040cd85a9154e160401481cd039639b216bc5b1154e0e8a0acc6330bfe180c4948523015217442e782d707be29441e5898906e20da40ac831489d3005402786270ba208d400a86270f320054313862310da0abc45c804f0ba234fc56f85cf0dd2045c65a83cb06de0c5415f84e916ca09b43f286270ba208943e881e70e161eaa274c86d06ea263427446e98dda005235ec7250d791b2e092851d11f11a8e3e887250fc91a0e1a284668ceb17f413689d68c97046c64b431d822a) (ReplayFast.packedGroup 6 0x9f6023820484b70d4429841db83b604bc0b04195832a09a2121c5b10b4e07040ef41d185b6074211fc6a91075086640d882110162dfc40f4217847229ea0fcc23914fd07b638789430ffd074671189c8835318141a98d1082d7200c18787fc82a30fec4438917153d053e0cf811e827f068408f409b83460a5a021c0430b4902460468a1280df01bc2dd80d90432026c037814f02d61dc409f85bb01b2091c11a81a9046a02440a88827103e0a4441241a9903a20f441d8e91073e1c443cd8a7913ce24f20a8c15101221dc452781ef03520f942f6878f0e761c1c1d8803b1416083a0d4c8511b52210c57f80db0f3a259453c83b9006e0b940f6415181221e1c40340918ee2206c419883103a20f9413f8a3e80df05ac09f85bb01b2026c04881a90a5608d41538c9f0d5a03e407a82170da609ac6238a5b083e0c8c1ea806f116217541b7815083530a1431386010c0629bc1858c9a812305ac09f81a901221dc4404894d1cae101c307879b1226321440341a9813616ec06c828502d615dc09f82350416044407b80f5110e0eb4626826911b2254c1a282990f460f6c029834b06fa0b6c1de871512ca1d1c3ce81a9107a212c4fb88448353395c0d48da71286321a0d4ce570c2905ae2dd80d9013605ac0bbc17b02ee35f42ad802f011e09a413e8c4482ef15740bc8d7c82d716ec06c80bf027e16ec06c809b048618fc12d81a902d6138c6dd823f04da083c52d803b0bae25c404881f907ca17cc2ed817683f307e4418425b8b76036404d813f048618fc086816a848705ec1428c4d04d202344308c9b1c9a096a09fc09b048604fc24f862d19210e2628f8a74832f006c0cb438388d211ac1a78c09032f0064298413f813616ec06c8243054e08d464f813f032e0b2407a831d1a962a24654845f007609b423684e30ff60e0c40188010eba1fe21c1c835107617742f942f7822a0e7209fc235027e0c72121c09b0956090a17ac019023a232213fc39f0f35090e121809b032e18fc4998c91094a36d41ca8e1d0796395c13f8235103a207c1df806f1a9509fe51f840707ca1e6c62e8a6a8487026c0cb824284cf3114623820d023a012c00f4243846a0b24121849f0639090e31f813f12dd065e11a81970639042e236801108d1039e1eb826681371ffc2dd80d90136039c0858219017e200c29c8800821714dc404854916aa2004285817b09b9039e04d85bb01b2039c3c7879d0ff6042c40383e5147e202405f880104323912092c8a5018f031c01740bf817e0c0445240bf8ab202fc2e9802e82171fec18a81251006202465084071002183c2d9810b16021fe2085c513024a12940ac846705a2266468883e881cf026c2dd80d90e0e259438787fb0fa211441c280e71012101c53c89a30ff2042c65487aa821726b44d7805505e9039e1c287fb0fa20494403850907ca0afc4d68b6f0f56042c3de827f1006191434a86e501ce0b8c4d1847b080a3312073cb6f070a2cf422882f703ca0e243b3872b01cd042e085824307061fe21c2c2e507090e0e171847b0242327a17bc45115b90bd61f18adc84ff127c3168abb08d6119c07b852d114a023413541ad88420aac31141258c4e048e5b281251a21031e210862281371f443fe82f70b960bd42f485bb01b2091c3ff88090ff6200c5aa840709621ef408185eb0e521d843ce8c310c1e18542da81ad09f6031c02483e7167a10ac386809b0c39031e0818407088628ac17282e710f219bc33386d504fe031c42e81230e8624b45bd8644818f031c0618a790e3200e432241ad93ea16242c587370e7e06b40ea89630cbe29e459e80c7070517ae203844314560b94173873b0e0e2594387879912621e7c59e8a79024619ac42e80590c9912c63ff82f710061fec2e5880916aa101c38982f50b7603642f5879d1942185425888008c3b198410245eb92ca17aa2fec73911fe1e7a2f5ca790a82014c3878c8102421b1a258c4b1053208e42ea8a9716ce08741e38887064a3b3a2e5c7fd0fa20bd42dd80d90c4e169402184e305ee1ffc40188010a72334c3fc85cb0f7a285c39b88d1190204841538ae51851172e3ff8803100214e466987f90c4e1eca2d2c5a50bfd0bd63e882f70b76036412385cb05ea201a2e5c8070b961ff22e9c08f148d172e17b85bb01b21ffc40184f70b961e3c6c687fb0bba0f942fa826d10020c044528a808b9713dc221873b0e0e248422b87fb07ca2c2a180c3270ade230a17ac09110121ff43ff82f5060114d6184853485ef16ec06c82f70b7318cc3d88c3685ef201c17b88090ffa160c2dd80d9048e1fec3ff830187ca176c18087a1127a2db40638a7d0e51136665e82228603176c37687a1127a28fc0dc86da85ef16ec06c821985ee18b455d8d070c5a229431141f58fca1f4418087ff0432005420184d917061e744b282350b3a07d210cc015082e100c26c82350b3a33e409f82188b3b0f0439744d98c72127c64843018ffe1f4418086350a41135e2ef85e310a10c062f58df1060111866e987fc8603005420b880885770f9447f891318ae2ff206cc0d91009071628981151a3e0caa06cc7ff038a112422185b3002a100c06984d708c21e1452f87d101b21ff4180832b103e211415d84c481b3110c31f87fd1922129409f80d91b69118623087d089af110c3e887fd0957))) (q (q (ReplayFast.packedGroup 6 0xb7c295801105aa04a42be88ad02ea2b2c04683dd04c60d4c4ba42df802207d62e981f5110507e61768e9703eb15b4017413f99d607d4021801103f204fc24c81a90afa05d45658263050e313408f41a9890604d407c8d9c827f00440fc81f500860ea417682d5025215f4456817515960f740d48c4d027d04a62448e9701f204a2107c13713aa29c410d857d04762fd20fac1f5002107e65b38519064a181416f83de83eb08e4539416b8ffa2004222816a83a328744084133890a32bc24040438022123402180f1826e01ca021c011008618fc0788ad9026506962468115070504ce24681f5176e00a42e9857c81e3004424686dd11c9019e1768067118d010e008848d008600ac016807301360bac68a836f025a34041688d111511039e1ba83710901026e07a88c680e7120c1bc8484808700442468073008612346758015011a245c23380910c09010e021851302b2026c2fd80f701ce137a04dc513133e119c048c2d11a2101ce008848d19d6100400a808d122e11a4176806781ea121200ac3df14a20d04341401180de004420b8015054e2f0a032c639095a019a008c06f0b76019403780730782004431c892680d311242644011802201bc03983c10cfe08d4187872f01220a643d18415072e026c4a68771100e202411a83d90f36244c3b78a3d04da0f84105820d087203d433d806911b1026e0378415046a0c9c1648c4902f603c41058269041a03d41ea88d900d210e2048c06f00e60f0411a85d50436087404b8c4507e60e6c07a8a5b041e01a47138b74802301bc0398133013601c403780730266026c1e08217001a004415182a5053212940488771034a202400683d90f36244c0e88a3d07c200bc20a8397063210e41b881ed8fe60f7a0e8c79d0e0e33a4017839706360afc20d84e71bad069641d8851108600bc1cb81d1063102460d285171b2200bc20a8327012106962348c4901ee1862099c07300de32a434d863500e3201c02fc3d7101100460d2806f00e60044014807100be3a9204dc3c10c6a0fd430182891a220e6c34b407184762e62008c3c1002201c4187802f082a0e5c02f84d9044602343f98a89052e31b421c40718616105420c836880230f0434d8141047618d410d821d061e00bc54483e9082a0e5c136808d07aa026c21c8133002201c44a687fd0ee220241898e5705b6201c2f781ed0f1d06960fc806f00e6069418783c100be13643ab87f307aa0f6c1cb8438867f065c04d41f9995201ca0d2c3f5072901ce03785bb00e601920c9c74b105503c6622825d08620d141ef409784ca098c0468dd080e7025c151807300de025c014802d0c721a6c0fa409780e601bc31c80970a4201ba04bc06f00e60ff40fc83bf09a212ac0c985910b32165c29b839f053218e434d830f096e00bc1ba855b012e293c1f083f71b2203c402f843f0b9a087c07a80f9034a09b4235833f1065064e037807303f20efc26884ab00de0ff431c869b061e00bc1cc84610b5a077c0cd801903260f2a230c39907fa0c3c31c869b09da14cc284809b079703c413483d516e90e7e037807309a212ac31c84610b2e0f2c140839e88c301bc03983bf09a211821cfc39f078a10da284c8b3005e0bbc58844ed8de22a6a230c06f07fa18e434d830f08c200bc02f839904460e7c2d684311511134620a84b1883200ba255c07300de18e4648807300de0ff40fc83bf095612dc31c830f0ba2089401783991aae14dc2ad87fd0e9613b425844b79062205c3f087cb06e61eda258c7ff0ff2334c3fe44ab80e601bc31c869a88d7176c500446183be064c0cd8262879700ac2e98580877f01cc037863918a10576014802d038e32bc13582631bd205721cfc43d0fe603c4056826483f301cc03786390d360e7c0fc43698ee61d5a0fcc06f00e618e40fc869b093e0ff41878369005a0e646ab8375012e0fdc6c8852d0b620664464436980de01cc1fe830f0c721a6c3d181f580be1d5a039c06f0b7601cc032c06503e901ce039840306d233e41df877115790efe039806f0c6a1a6c037839f883210541cf43ad8c6a010a1cfc7730f461d5a1cac6351a1d0da60378073082a0f6c1d64351872a22042334091989202441ef407380de1094185807306a20e7c1e587710aee253436183bf07d20f741ea836887d309ac07c84d918fa086a1b4c2ef1cae0f7c04683691caa0dfc1c9801f02de098c136819f0ede01443c7879102421c3c3b1858909a10efe14c83be879701bc212830b00e60d440bd83cb0f460c9c62484e109c614dc1eb883d1032334c41943d788c21ffa1e5c06f148e2a0404683dd1892026c227823502560b2425b814080e701bc0398d9107e60f540b7811304d210c4393428198da3642039c28100e601bc18582990ee220241dfce5713f21842039c2810aee0e7c177806f00e602341ee83691caa0e4c00f82d302de044c13181a308d90da673587570476303a039c06f07be09ac0ba80f701f200bc26c88c704360da402f807316e90a0603783bf07ee36445098280877f0efc04683dd142631221dfc3df064e0eb63d18a46873f01bc185830e872b11ac0d0846686a3168c41d430f811e0a94135887704ca36440bd80f90f86113c00d8296861718d41fa89d10b4a0a24688834b068610f421b8ccd078a03c2148c2a70c4509fe42584f71065) (ReplayFast.packedGroup 6 0x258c39587ff0776200417388ff034e112437087fb03820f942158a370762086605d80631745070601b8053034e0ab4483821d00ae08cc3db416d8386037c05c80d901fe159c0b68baf0b8208940e08b2482db1ddc3ba89130ffe05b440f87ef0fb61cc4421416d9bde11241be816d03eb0f9438d41c38d9e03fa0b6c7d50e4a1fa205cc80501fe05b40e180df017207d410c85bd0552293c1b0430b9d220d2a10cc421083e0e2418541f581fe10840fa8baf0b8208940e084ce83eb100c07f858303860bcc0d387770eea1dfc47f89630e560ee41dd87fb03ea0f945fe842908560ccc1ab838f017621920fac0ff02da201a0e1c40301be0f7406c85bd0eea258c6cc416d855205b468641458b7a24542bf40df81fe037c1e4899281ff07d40a280ff100505160088575087d03fe40081f5002204fc2308575080603fc24c899081ff03fc31381c281ff1fe44a687e501fe22443c8814481ff2dfc10c87d710620e2c6d180fe88c308d46a4443f891a26420fac1f5087e0f7406c443f9002200c0fa8403083716f43ba89630776014c3be8747055a106a0fac805080616f43ba896303e90d76388874306b910c6029841b8ffe0fa65f9826e876f014c5f98e9886bb0eec137805317e501de63285bd0eee1ce427289bb139e26cc123877512c61d3447f83b9077601dc3fd8b3d10e2199c02c86af0dea0edc0b4853d06b907d61dd805303e90f7615488a887a3204c4d5882c81bf107c21080de85bf180c16f85fe86bb09841ae878c82db221c1e8816c87ab159c12443c9892a02e21d4c2ad1d490e562b88248870712a4698438182ea2fa2130c26109990c2e622830a86bb0d74196433386720ccc214437d90861fd439287e086ef2984302436b8fb61f7454787e086d304745974351846608721a5c835148220a2089c11308d10cfe48b801f0c0a067c234430b805e05d4452826285bf29bc34442618b66132a0cbc0e7156a119c0cb835084832b3c46d420f900e166c3f242098abe22da0fac2ad1cc1070e1568d1a8383107c2108380818f33d406341ad883e24ea0d4c56b0c51069600e82d2833b04c411c816f996629ca09fc011008605bc01584210556023c0d68a851786189c132826b027e02720b7c04300220a9c09b8d47193e2d3424140df805e0bb42ba8ac881bb090433c4083932600ba021c0430022020c249816f132600bc06f80dd14e105be1bb837b0901020e041804300220f6c0b7802901be09ac52380f90afa2d120b7c02f02ea09ac18781cd093205561768ac881e7070c0e384828107010c008813700f9010e021801101e6020c24986390ac20e6407385af0b4e06746c8843d086e0f7c1e287f28107004402180f301060c2c0aa848d1d0e14ac0b781a50352311404b823507be082c10681110af106a6191895e834b004402180f302de055424c848d0936020c185809707be02340d2829910122d243b888090c221ff454a87c0834b04dc10d82df06d61e4a0b7cd9107aa05bc134819f0751055600880f101e5053e308880881e7010c00880f3092618e42e783c105da274a079c011029e126417680f302aa01d4014857d13a90556008814f09320bb407980f509120b54107414f81e600440a7815500ea00a4047857d04d2057607c848282ab03d407b848305aa098a0a7c011008603cc1b482ed0782175418581a5029e31141418209187a0fcc1cd80750e822ad418d414f82aa053c03a8029195505560968cf10afa070456582d502aa05720d2c04307820c2c00881a5067e11a423381131b0a0bfc6c880ad0871068662f83948253204c29d881081e700443d181f480870044021849301e20e0a04ecaaf14a2006c5564083864e020a021c0430706004409b809700e6123424c80830ee2253437783c90aaa362c2f6878f0f121c1c3cb83af059604a2041c56b1185010e021801103520e0c015813700e6126c2468499001e025c1e5808d04c209741ea80f301f6180c30285c70b92138c0d0821f185e14bc08f805301060d2c01d816b0a6e0df416d809d1032211441982cb088a191a04ecb4b013a111429d8527102502760e8809d09690f2e1ef83f9110e34441dfc16f04d10e0e3d18042861f04cc49c88b909050b560e6857c835333f40a9817b0c0a21fc13440438086004424980f10b7200442498993035200bc2ab808f10ee099413580f905aa006c0598a5085ab113c14b41d1903e20fc0e8882a8253202c4098ca11021025e1ba837113a9010e094802d0056010c008809709320bac35f836f05aa22fc4c68d0085ab04a4008809705d60b7a04bc09719d60f54132826b155e04fe07c844e812f04a40218011027e0b54187852b077e0e0c6a6837106a6311404b43bf80860044094813f0a560b541c18d4d06e20d4c1ef808d003e05bc1318d85075304dc028439596b62042187c0110252010c1ca837107be0c3c1428096861f03c424d847f061e180c1cfc5c904350e56094838385be0042187c28704be31fa16fc13713aa29c410d8375133504fe2b58882825304fc021801105be14d4094849907060c3c0d443838ba607e660a802e82530b7c0fc82ed002204a4187c3d5115a15f20fcc0110ba607e216fc13f0c7e004416f830f093217440d4857d159622b40ba808d04c608246c24369890a12040e5857c861f0bb41d4813f0086)) (q (ReplayFast.packedGroup 6 0x1dc0a285bd0efa1d1c083814b009e054417881650ffa14dc1d38a1919020484111805d079a054c661829306221fe20a9c1531cdd059603b802e82a302e403b81450ffd052e05c8754828b33d45424107817e003204ec08904ad011600a83df14a2117c1a28de2801b20142de809d001a02e4083804f008a1ddc489857f1bde0aec3fd4107808a02e404e81070abe051409b8ce6820f190c066c93b19be188a04ec045100d00360228077017222c415385370c46190c2ca855f0aca00bc04780cd04d609b404e828305e203dc07c816d1192327c1e68a4f044a08c42e0800d0eee1df418b88ff12261d1c44f81e31aa20ebc16585e6819b023c1558264808b201403b80b9008a02d64018bff114633d2022c045017202d403b87ff019a0d543fd85bd0eee1df43ba87390e9a1d8c3a388010fca112429c8c270bca0e1435d81eb0c9a000c32286f90dce052c4d881e502ca286c74f83e30ccd03362c1857b19ea189205ac077054e01142c180b9116215ec1aa85370ffe16f43be87750ec61d1c4b183850ff620044468c2708620eec0668451016a0b9c2a587bc819b16f43be81870ffa139404c40b5895218941ba8ceb07be295c035c08d122d011605c8a2d1006201408380b9145a01dc3fd88010fca01140e4806b159e1ef43e881e70bca170405a87770efa113447f892d0ec62cf458d8151016e0abc312853716860334271864515d201041f089dd048105462e0877711fe2cf43be8763005e0d542b98d150ff20e2c0a88b410a7e2bda0a8c77f0e561dd44b1840916a101ae42981c106f2054446240458fca17943fe844518ca16f407e87770eea1ce447f86e10d4626cc4dd81eb00d60b143de887307ce0ec401d80451c661eaa0e4c10700ee04dc08a80fb0e9205f20e0c1311ac905b602e835080d7242c0988bef192e08c452d806b1846056a0b5c4eb03aa162a066c0cd168505462488151002a022c48b8377067d041e05c8a2d00ee22c415385370ae6188c017808f1236226c1358d110bf203dc07c8a7107960d0464f805300ba11b4112824502d6127408382db17ae201209ec12d00e504e6165870480ef01dc09c8010820f0a4c66181c919b60c4206cc7d3143a1f5a05dc7e90fd628743f34077834e02e403b8139017620e406c855905520f5442688410bba208c42381c11b0e2974273840508121e4432b87510df60cb43b440bb81720f5405d40ff8a16316205dc0b9072a02e403b81390176013c07f810708a2069c01682490a6e32d409e834b1bde16f43bb877d11fe244c3b1816d103e2e943f783eb03862d744e281f682db1d34489844914ba139c5878a8f1a4e1fa209ec8431092209461385bd0efa05b43b18747080a0e141734107903a1fb441d85df05761ddc6e640ff81720f5409c80b9017601dc1ca85bd0eee244c11f874d1bde293c4a686e101fe1dbc2f68ec50c163a9c6d18539049a230207fc1a71086041c41240bb817602e41ea40bb80ee04e42ac82a9027a11440d385bd0eee23fc48981d70ff603fc3058843107e02ec2d985ed0be2070c27e84ff178e07de204840510f502ee2ac85bd0eea258c3be87470ec6114405c82a9034e23841248537070a256c17380ba81ff16f43bb891303ae23fc12380ff10923b1458785dd17e20ec42f68bc703ee13cc68540ff8b7a1dd44b1877d0e8e11244708539184e0e142de877512c61ddc3be87470ec60b9c07f41d7903a20dc41d8a5d106904f612381a7149e25342de877711fe244c09e87fb020e2e943058843107e20ac16685f513b207f45e386d0820f16f43bb8913020e2124681882c820f16f43bb877d0e8e244c29c826f14ba041c418413d861620ea03bc1a7017204e410c807701b204f422883570ffe1fec40188010b7a112429c8c270efa1dd43b1874712c60e1447082e7083504f605c8219100604e403b80b9072a200406c85bd0efa1d1c0d387fb027a1ffa03bc0b9027208640d3855905520ccc3ff87fb100a200c40080770b7a112429c8c2708a21df43ba87630e8e258c470838508620b9c1dd407780ee1fec40081878b7a1df43a3813d8a7209bc3fe81078b7a1df43b1877711fe1ce463284e51376162c09e818703ae19a435b8b3d0d3a041a03bc5bd0eee23fc39c883510521f6410e807686971fc42de8029005a1dd41a584b286af00a401685710a2639ca1a5c249055a32bc14ac21b052a088a199c28507010b9e204865710ba1b9c0f28a1b084e062c58e421d906a20a44dd8835103a20a43ec8409080a273c59e887a8433159c45041c99986358a09ccd350173108420f80b9005d04ce246813281bf079c5b040b98172037c00881c9182615c409c84830b9235220e4c0110842107c0e4830f167e32b20e1c3e50eee1dd43bf865b11fe258c3958a3707620ee41dd842908560d5c10c40df8172156406f80d9080616f43ba89630776014c1d440df900a16f405c877512c615c420180de838321044268823108e2974489835c817705b440f88350c1616f43bb87750efe23fc4b1872b07620eec1dc842b00c60b9c05d8ad082db16f43bb877d0eea1d1c4b180ff8776014c48983b714ba0fa441d40df87720b6c56440b9883e03fc2b380b9002213bc3168493039206fc49b84870cc60c0c4c540b981be02e406c8403038605b42de8def0eee1dd43bf865b12da) (ReplayFast.packedGroup 6 0x5163de813383de1ff4081891906b1049611a820c823f20342728810822f0fb42798a3c813f16cc2da8a6508b23184101809f03222f52002c0050721041e142864a81cf0e84257831881b723d406d4019803205cc67f40d9868e0d3421e40d781ee1b7c0ad40d5801a2022069cd09005d0336249846501ba031e09b8afa817f13e463c40bb823a007a05bc0f515f502d61fa85fe814b126c2e8409b89360672043c0e70651021600f891714e901de0068422802700340094069821a04ac0af404f891e119a022ca131a5100e63968832801b00e400684170c5e03340084039900a00e40068417008a32ec02740598a221db42d4404f8072011465c80c6808b0034318880300720114180800d06aa18ac31884250c1201dc3f2804f0ffe16f43bb87751226258c04c867d016a1fe41cb876505b627ac04d83b8809f00b4180800d082e15bc0528aa502ae138c6c885bd01761ddc4898814808b003431888030072003420b83950c5602fc02c804f100e1f943ff802f0bbe10742de85370eee1df43ba89130e8e02641c280450b6e0d6a022c5bd0eea258c3bb8913001a10742ef84bf082e109430486e108861ff446980c51c621f445368913138a177c022809880b32a141568144808b19f4357868d0d9a1b8422586451d6e03045c0808702e100e64028059001a105c0228039010a187c55d806907c2196403c406986de0dd4015800d082e36e4457843c8073011401c80c680b3011400684170521011640080850bd201146f7800d0c62200c3f284e700b21ffc22485390b7a36043bb875112261b84034824d151d016601c8085008a02dc069802f0cb2021400686311006139c3f285e91bde01e404c881507c202ec02c87fd03d619146c082c5112226ca069c225055e034c3e88acf045604c46ad87aa81a735540b680b98f7a08b43d540b7801a18c440184e70fca17a46f784250b821e2c3bb877d0eea38c413a827712261d8c3a3896300f2025404c83e110f21bfc05c80b70ffe112429c8c2711c20e342c440b7801a02dc05d802e817317a46f788030fca01643fe81eb18660b1432240b78c62200c27380b7083a0abc29b8d550f7a02e474d81d30ce502ee0158115012e036205cc36714c61622022c045100102d64d1809b1421025627e8bd0808b02142ee8095008a0d54006863110061ffc27384490a7216f4478877705ca244c3a68a0d151e1da403483ef07da0c7c0c18b06813703242094095808a15cc00684171161011601c8085005e17a400684170556023c318889b04d609b414080f9008a327c4a682250f161774400408580ee201c04a8039001a105c042809b022e1b14017409b812a00e4017800d082e188c1fa84e906ea36e412e89d0810b025400683f5082e06b404289d118420f7c1a18a50812b003420b862307ea035c6f083430f8502160d68039024901de006862b100d00e6006841700720ab43114039801a18ac31880770072021404a80d30fbd02564038ddf1005021600684170492072c1568029052900e600684170492072c0e382ad00ee18ac318802910c6327c111826b052a09b41128053010a023414b817f100a201c2e08bd70eee1e04489836b0ffe00e41728801122617745f88a6d16e501de00684171a6901664008b590ff9003605c8077001a004404a856900b22be40a2801105d6026a02cc00d0172004404a820900b204fc03b80a5950a05141578327154a0d8c0d44095801a004402c8095091a02e4104819700ee02945db8573016a0abc5388e6f07c20c2412d880308ce0afc4038a39100102d624686bf118a04ca052c095001a029404dc011091a026c03940a5801a004404a848d00cd025605280b914a6003402c80110176126405a861b13a629c416d8053100e15fc04a878e81770034052802b002202d430d82ed026e0e7c4e940b18162326a05ac0a501720782052c0a5001a004403b80b9127600ba052c0b5001a004403b861b014a126435f40a5801a04fc03b80b50c3618b402c8011017200bc09b809713aa01cc67882db0b8e1724007821f014a0c240be8d0501f6047c106803b07c20ec4384870711221bcc3c781d11cb21fe44188b7f109102961ef83ab014a035205ac00d002201dc05c86250ae600ba02cc0b9001a189c31182af001a004405c86271276059201ec48b090100364028107001a02e401e80590ade0c9c30f8643016a350c28380bb09c616842cf876505de052c2e087771226201c0a8c3070fc9052e1128acf196230ba05dc3270ade00ac27087ad01ee02c406c40b5864e22f43c1815c81332714198874480b302e4006803d19be18945f38622807b00340a5803d0a26141a01ec00d020e052c05d85bd0efa1ddc47f87390f0202e403b81510ff602d43ff87fd0fa217f459e83270ade0d540ab8507110e138c6dc8099007a021442e805900710546193856f0056055c270888701ee036636b8db8817700340a5856f0172041c19386250c3e0a6401583a7154a138427185f702c603dc6dc89d50dae021416d82eb0b7a1ddc3be87390d9a1bcc40180bb0ff603640f382590b661ff44d587f88297003405c810700ee0514027814b02a2144c200846705a223e430d8145038a013c0ac85130802119c16880f5057e286c1f0899f067e00bc04580ad01c2086c0878d6082a301dc67a800d0172)))) (q (q (q (ReplayFast.packedGroup 6 0x1ea020c913192a019436685df03ce1b8409384c310dd00ce49681e704e6081448985df0be2028464a8a49001a01943668185172e095c061803304fa022434886c9008202744274041925a079c13982051226177c2f880a10d9a32540c2825700662e5c06180890d1e13d40208a49001a07bc56785df101220040c18b930dda1ffa04ec127045d00862ef81e70dc2244c64a88ef097e24b413982050be2028419e80411492000400680650d9a07bc010882f106614140c28b97159e060c12b88290066112c32886530d261acc04e40219226177c13985f10142325419e86cd03ce0ed432a866f0d261acc0108eb6808324b40f38273040a000448985df192a17c419e80a1021220b412886670082038a084c913001a000412381ef0ebe3254271810f021500064898065021200342c180990d5e1a342ef8a6d109e09cc64a86cd125a079c000825b040a010401086e1013a094a12dc913192a177c13985f1067a079c0bfc17f0dc1042614a8913192a13dc2ef82730be20cf44738a8f0d9a24b40f38a6d013219bc34686af0d42096c010820104520422010c9130bbe29b464a86cd03ce010437080890186008214ac9130bbe09cc00685f1192a0cf447386cd125a079c0f78a49040a08940508acf0caa19bc33586930d6601043708021053202745398bfb1079027614d829d170a0272010c86f0ce200845c2425b8bbe09cc0f382530d9606c401140e381c61b82128c3b509fe20b20bfc18f0d3e0a52032c06501a901ee128825701862cca032c0110c1224b448988ff04e617a40f381ef048e01ec0bf8ccb1006124c31c825b0bb208941008733008e1ef403287aa84b70f041e287f9177e1eaa0bfc01108e224b4489827303ce1ff458b817f1006325454784e31002096c23480fd175a292470d82250b3905fe31c8af102fe08944ce87aa852f09cc0f382010e662c52010c02101110196032880309ee205214ac45302110a4e2de877711fe2dbc50d8b3d15dd0a2e2de88eb0b1d0a06289814b173617fc254898e84f337143e3423b89e608ea0cbc0110932065a045c13f011506e60dc81cb827e3b020dcc1b9094a065e648819712a906e60dc8111039506e625281c103720a3408a89c284c71e8c13142718c72305a02bc05700aa217a137c2cb0f19096e2468466849b155c26e424984f22ecc34c4245893a2652120c40701a908fe24e893e81e703cc66c85aa80d3002c03441b788f206dc23a423b89ea0b8460182fd139105962b08164819b0044066813f0086383a116c41118e9089e4a7855117c50876659821a843316f448a8a6c84130ec41d78b6f15e507f631a8aea83ef08d409b821b185a23620fac3c512e10796207891c83c7127c46a41e18b6606f464140498b6a012435341dd8262088a0e8c4fb02022d6a0e1c5c10eee244c1f68977067628f20d1cb231cd106460068df2827b178c0c84133875a0052088c271002903c6005885480ff00ec029807e8163045407d40a993f620ea045c4d70ef61fd2033c77503861e5c0ab40438136004200ac015110e019c145804280cf004404d801507ea0742021c1110161005600a8067047601bc008800d008604dc10f821b00ba00ac17682d51d2d019e1748010805308e45ee4015802200340218029091a005448b833f0c0a11a408a8a60802b0044014848d01e2068c0148011091a3b3c033801501160c3c538406780de00440148067091a00343c2819c80cf0044246863515d6019a014c06f0022068c006804308ca0b7c31a802914de181405483df0f0a255c0998e0e80530034021806f08ca0b7c31a81a31c1e01bc008849b001a010c014813d025a15f467841d7803629bc5104029801a00a43c28e648347003400881d7010e068c302804308ca29820ebc1a30bfe1724008849b01a20b240e841a380de00441a280870936123429781a30c0618d42e482c303a300340e5c0431c1d066e40085e1101105163d587d1044e1ef2099c12d19e102f63ee81cb0fad01ee403877b03ea1fea037c06f09260042037c3150c6601bc286819b186e34b43d785d10b9e08940eb8c17078e05143048df3017a01ec3e887bd0fca079c09941458f5e18cc0cd8d2d0ba201bc2e781d7078e089461b850d062a00346f987e3106621143fb8445028901ee0e8844500f61fba0ebc6330ba208943d7819b0c0609b46968c37062a1fe43fe8adf03ba075c3dd81e70f7107760eb87a517a61ee20ebc7ab06e61f420e9c173130a00ba0e8cb690fad05160f38144833701bc292888680df18cc2ff86010166173c0e8801f033616c421a82d70606274c03741d18c6602cc00e8349048604fc4ed828e83972dfc3e941c989420e220e2c04b03b901162898c3511c6233c0598044838314a4374407786f601da05dc0bb041506e6252808482df04c424b816e835b08c46598d5481eb03d423e84688353156c2ae802e833b274c5db83790af9034631a85fe819f03440678222832f0f0431f402d85462f92015c02b005a0ac20c8c5530536184209ac1351596120a0c3c4910f2901ce24180730af9060e0988497030105fe1e288d682e7158c2b0802e82e32e4c30b885c82cb0bac56140e78786002c07341638bc603520aec64905660eca0adc4a70339055e30781b90c25054e05a891707fe0a24301414b8a2617fc233834d11f1) (ReplayFast.packedGroup 6 0x3440487ab01ce0dc41bc8006808703bc1fb8438800f1eac1e180070b7a1df43ba874712c627241de880100a603c40778ac4801f04ac3e881b9045600cc3ff8003159e1eac0038583084a16f43be87750de61d1c3cb8963001a20244d18a111222032400785b301f2154c280847a801f010c23c400785b6039c6c7400380661ffc00187f905c608943e8812b159e06e411580330ffe000c3fc8007034e200c0a085bd0eea258c64e8a11080603241ca81111011001e4018c270b7a20043bb877d0eea1d8c37987470f2e258c64e8a1100fe00bc003840f01a9001e06486cd0f56003c332800705f6016c4ad847b0b6604843278d5d036a053a03fc0c90d9a0d540078665000e0bec17c82bf00b6256c4a1847b0b661ff432781ab036a162c30884e3101215bc3ad405b8192100c29b85410a86161440482a10d0e22c42748035041d003e02986810ce6016c2a181b703d200d423d85b3024206bc0da822104b218443f282a71011000e3e8822b0f562b3c019812b044a000c00783c30016020401780d7057e27ac03f870481af0e5c189831b06f22afc25487ff0ffa110c4018163101222c427487e5100e035c27b87891929058e3ff87fd100621a44a240d782c6248a001c0330ffe2b3c09587d104561eac16d82e50786002c40185bd0eee1df447f87630006110c23987fd09520adc18c82bf06fe0ebc382858903160cf443a4003900604ac3e8822b0f560894567800300661ffc16d85bd0efa1d1c3bb873910ce00a40b187e5001a20240cd8b5508ee048406b82bf0e0a07ec22d87fd021e12e206bc3c300160c4c1cd839701ae3444131400380661ffc567812b0fa208ac3d582db0b7a1ddc47f873905ca0f0c112800b01020bcc0f481e703e207cc00187e507621c1437382bf06720b3c189892118ca0e6c1cb880710023444017817904c50106245804080cf101c03341718bd200a42f840418a1601020b0c5b30491057e0c884c4825f178c0b84069846601a2007cacf0fa208ac3d5812f001600cc112821b037e003c0b0414180661ffc0a0880080671f4411587ab02562b3c11280d300661fe2069c00b078602040694033844a2b3c3e8822b0f5600cc02e897a80670894567800d101200cc400815f0b7a1dd43cb8a33053229ca0afc537181a2d22019c22505e60034098815f0fca29cc0198a670b0e230a0afc247013a29ca069c1310016034a08fc00b093a047a095cacf0256089410f805310d604241dd40d3893a047c0ed80d2823f04c4122815f17f229ca054c5e30c25004e01488490152047a007c00f0025072e0078e208373003c5a941a3801e1daa0cbc00f0c75064e0078640827f003c31e411f801e213206ec00f079d030e00784ba8137003c25e406f801e2012014c00d100e176c404401182620872007c011001a026c09f87e500de003c5934015823e204a007c011027e003411a846501ba00a400a84c10136031c061800f0b8e222c0b640298052201a037c02900dd05a65988168817708cc47d81c50175056e22a8704828b06d436d4031806219220a0c86913ed04ce0298a70824b046c481849108d20d3c69e41118a821dd43cb877d0e8e3acc2a081e505c6193c23d40f98ce630041c840e989920984226832f06be2c1c18f40d1888e224a04ccbb90ce60262052c443044e068a045c5c10eea176c48f81c310f5010e0db864e808301042ab80f2805304fc021802900220294045800f046a003406181f7078a0202061c09d0185033626e8cd90b590206076805d01010296068808b0c72314407480a50052004409f849315e21f9411280cd11de064c40a878f0e761b0407c87d704de1f4a07cc2970ff90346006880900860342074c04301161a6c31c800d039503360c08b1f01f2335445e40bd817a1f6a052c0290116004409f848d0fca0294074814115f62cdc15f87bd0fa2079c63387aa814b056c0084029811600341e0802903c6085c0dc4029811609c42f4800d032e1f44045800d078204fc052800d101217a40148e7c814b1cf43f2408b801a0334008880901160294068c13f1d7d02962f482390c7e0292045c7fb0bd2022c1f280d10f3a1e6c38389130be209b444c812481a317a400881091012022c3098299018704dc227406f827e201c0fe87e500de18d43fc87ab0222004400a89d10ffa130413687d1008e079c04d81450f7a080447e80c280df18d41e281f500de0fd400a813313a20344530886101de10ec2208415074907f640381fd0021076639086730d09066641988451866212a0afc15f03320582034c4af00d1073647f8898835b151442e403f807e21ca05bc0b708d1063e2918606830b13943fe417f8ad613820aac6731779049e152887682170b2c4668457031e3a82084c2410ff5019e2ed806681c705cc6a740c3808e0762050c11b119e11ba04ec02b056207340aa4089826206b203dc3ed15a901962f086128083142c12640339ab21222010c1f10b81000600688091226177c000813b14da0082000c0411226177c13985f1125a07bc567800100650106032880480672a4c010c5df03ce008448982730be2325419e817e800300844898c95031e177c13985f1067a0004496872304522a4c0208504804324b40f38273040a000436689130bbe32542f8833d0142008422880330caa141434986e10986)) (q (ReplayFast.packedGroup 6 0x1ff43e880df0fc9005624b83f50c6e17fc00a859318190066530818e802b18dc1fa86030bfe24a405680d7087a10640e9401187fa002603780150032011c00480110006144c00d80b901760b44694401180de000c008801b1012064472b880310021f943ff87bd0b7a112437689fb0efa219c47884110e8e07ac1728b0d08ed006e25481190236192c05786eb122e0282008c225091e004456780b9038202ec00d8084808f01bc004801900060894142820b009a01fa004c06f00122022010cbc916f1002601080190012144c00a83f501f2011c13688fb0b7e1ddc49687d10fca346452484a902b1008600c807d0013006400a802102662d2440088030fca17043bb877d0eea1dfc3a687470f2e258c48f868b045a2f845dc8299172619cc37b866500121ffc2248d21070a093c4d84009801234642478115026a0672010c019002a066c2e087750f2e01240108576809300841fa815307b20a6404b80f9050e34441cd82d106a60c8c39a8140804301ac010404787360b44548402181f20244027401d8196051200cc80900de00640998021002a012440187fd0fca16f43be87750e8e1e5c4b1891f0c1e18445dc822d08060a64339801d0ffe110c4a1890703d6219a00ec66507ea16f43bf868b003a011c00180091a31011e2b6856b005e05b45388c0f07be134c04d400985e604ec08f8d5503ba00243d580470fa101263fe8537003204cc010801510061f945aa85450a8e16f43ba879712c608b4339801d900616f43bb8739047e34641fa801d01260a3405f81c513aa1eac16d89eb01a2015a00ec86101e200745104019803201ba003c0070331008e42e867310f202fc1668cc68033091c01084250bd2200c3fe85bd0eee1df43ba873911fe24b43a3879712c602f400c80230ffe000c3e884430f3235b40ff8081009207845ef820881031844116814480470a141fa80d500460d9426a8ce08047035428d80b6804320240378021100620043fe853b0322111401188670fca16f412783350eed00860468033048e01bc4048803033620043fe87d1060a111408280210e9e1d843ce8080808f011c5cf408d80de20245a4819b1002200c3fe80230b7a0a640c5877680472d24400897d1465005600a806e80330fd40be816b0832105400c80f1005e0a240468194802b202400a87f90b7a008c09c81790eea1e5c099812f0c1e100c3f2829d10062ee420082990a261fe41fa80f9034e1ffc061813b0221069e3f2851309223464510828d14e20c9467683de825f144c0974179802a1fe403e80228273144c2de87750f2e01f40998611025f14dc26d84dd1c3603dc5cd4023900610942f487fd004605e43f2829d027216f43ba879717720b2c3be87630eee23fc62d83af025e3a7c339871d07e202fc1c34139853a200c2de87750c1a058c018c96315c60eec018813882f31ff42f48425100605e42de87750f2e1df43a380bd0c1e100c0d340bd8a6e02f20d3ca1902fa1ffa0bcc5bd0eee23fc39c817880470b2c40185bd0eea258c3cb87770d9a23fc39c84bf084a17a462d81391d3e05e43088613045a2d542a38163080619cc358817d017e008c3f2416b8ada15ac258816a83332de42c6417983c216cc165888f13563a7c1f884fb02f105f61fa80bd02d715b42b5802f011e0f7c19284d31a2504ce2f187e481e3218415a40bd803202de46183251a220ae204dc325144101f628980f918920c946884015802a2002011cb5b1356008c2db8bb116c50056404806f002a01f4401853b0b7a1df43b187470ff22e9c3f2888d0136359c68c409b8a7616f43ba87970322247c3f28be105321df43b18d550f7a05ac09b80b101362bd40e38093122e03c204dc13713aa347416d802b026627aa03ec80300de16f43bb87390ff22dfc3fe401580de20242de877d0e8e22340cd88010b7a1dd43cb880303ca00540a989e117c20a6404b80cb048e02dc09b807d1a3a1f242be4097922e17e4046826480d70fd40a989170bf2023402dc2650f46105404b83de809b01ac06a4015848e01bc2de87770efa1ce43a3805b050a013452781cb1b5a005407e820b17d60fd40eb8dbc802b11644ef801480b7066c037800300b61ff42de87770e7202f404d84451001026e2de87750f2e1df43b187770e9a1ce40198459020a0f4404089ab102102064f08be10a760d9c065808080b700e40cc404d87ea0a1404d81d7050a016c026820d046208540be409b8466082c005810d013506966bc822282b303f40ac417382e6023c0d4411f846e047a070c2a501c1020604088c081b71fec06d87fe82ff025c0bf418b8e9a143c6264185801a064a0bec09b15f5008639d865b0dc6008422c41798caa1c7a0b9c08d158d036606c82d2825b043c096839c82d30c9c62441638a8e06b20a7c45d031a3a82021c4030085036e06d85c4828309ac047802f07061c0a07cc3f50c0903c607b817d034a11b203ec13700fa025c1fa83df0c0a097c68880fb072606ca077c48b02e6303401e89910d7e29a2073c23304cd035e1cc8415087903561fa89528193045459540a787f6007a040c1b102d101fe07b826880b70a14626891b014e03dc108403390060614400400f892a0872005c1370439001e2c583370b19000e0958acf00661ffc3e8822b0f56000c00787f9095e002c1e183a118a6) (ReplayFast.packedGroup 6 0xe140da8657022e033437d823b063e01c2023c001094203aa017c809001201fc3ff80010b821ddc3ba89130f2e054405384e30a6e1524400892f09ba136c02b8d6f09422e32002c5c10eea1e5c3be86f3084a1f9409e87bd0f561fe404d802d05c6001200ec01d10f2011a00ec5410099002601188090ffa1ffc22185bf0eee1df43ba873912261d1c3cb80650fca00b4027800787de09dc0b8400383de000603787d10046000c00e85bf0eee00043f28913100600bc04f877512c61e5c3be8763000e0124004800d101202fc022816301422adc74d858b0532200427185d300c5001e00e80030b7e1ddc48985b70166200c04f8095002e1bec0f4866b0c9a00bc3ba89630f2e1df43b1800d101227a406a80bf008a058c05080071d360b0416e832105790026006806f1012008c00187d10b7e020c00487ff084a02443bb8913013e1dd43cb877d0e8e1d8c00080b3005e011a004c06f010e00740048808810f202409585c10eea1e5c3fd801d16aa28fa041c01d1005015628a89e2809b13fc2c5818900d5011e2a0808d01961b6414f81b51d5a001a017c09f012a02cc43c402d88220a740544009815e002200ec06f00060034037804d005a007406b8083005e011c047804d0b821ddc47f891300aa0f846c880b702e209b41df4055811e106424583df0392021c285812d00a9020e245802f018e03b4047841907420f0c21c81271b2100be01780478916031a017c1650916020a016c06f10121f443ff802d01b6091c2e0877d0eea1d1c3cb801380262002016c7ff003a013406d80230a1605a40b9802f0b821dd401687f90f560294023402f8a1605a40b984a10b7e030c016c02d005e1064076805d01c1030e3bb88ff0f5603fc4d740138892030c00940db80de035e2df87d100461ddc00087e4803b01bc40487fb0046019c2e0401398060b8400e89be801300240094019803203a206ac01903c9034600c8778819b006448740c38032089a05fc019045902f600c8866817700640ab40958032025205bc009039d02d600c8a548167006453640af801236a2056c0190edd029e004870a814b006448f40a180322e7204fc01911cd026e00c814c812f00643c54091803223da046c0190c1d021600c8610810300240cb407f801204fa03ec01904ad01ee00c85ec80e30064263406b803217ba032c0190a0617bc0c6845880c72a940fc405989c623bc2ab84dd09b6015c24a8b8d04aa033202bc4dd00b216a40dd81de80ab155c26e83a1092a03ca026c06f009a1ff2029c00900e101363e8802300060132012ca8102f605fc3d14007803200945ce8006809f00640524021803217043be87630eee23fc3ba891f00422e54022404d8b821ddc47f892d1226304402785c10eee16dc026404f809e006442b404f888e01ec43a815b0405013600c873911fe244c37083b514da07a457784330765012600c827b16fa216a023c0190b7a1ddc47f82c70eea258c50882e30efa1d1c4968913043208ac74980550582191402b866702c206da022c0190b821dd44b18797045a022a018caa505da2752014c495026e0602011c009100d00660048028802b1fac4d587e68013003400c80150012008c0228047164e00c2023c50d0946295a018c015003200c43f240458a1a011419584a10f060c9470d8a2106d2029a011c06f0ffa005400c80310fca202400487fb008e1ffc2de87750f2e110c3be87470bc6089c3bf872b0eee160c0248109004501260048015003200c43f288090bc604244bf40478a1a155c0c184db164e0c941e98a20806314340b989e31a220c3200cc06f100200c422480190ffe005428e80091752283c08a80fd057e04ac2e0877711fe24b41d783e10c0a09b434c87d08063202400c80090062011c09580da808f00640188009008e04244be815e808f005400c851d020e254c1f083fb07f2039c00f80b9023a17045f581cd0eed00c600a851d00122ea408a812b0b821dd4351848b026e044c07b89d3090603bc53381a4803301bc00c880880371114278801a803316f43fe8801088a066c00487fb003200542c187770eea1dfc3cb872b00ca183c2a680238f2e055c4b188ff045a29e41dc86e115ae217436d81eb00621a1c0ae81d900c610ba00dc10108b100660048108802b01bc00a80090326202400c8513008a238c2ff80b30ff61f4409187e5051e1d4c0cf82808033006400a8009032620242f487fb10061ff45aa87ff0b7a1ddc3be877509821ce449687470f2e04ac3e88941003624ac5c18615013e06d42fe81030d49006e2de87770e721e643be874712821d8c47f840b081a2cf4011829303562e2a00cc0150012064c00c80450296124459381230fc90066004880900321ff400d85e9002a064c260812b0fa216f43ba89630f2e1ddc49687390212183c30a8a790bc6027c14c8053020607743de401b9006002440485470a8a14dc00c87fd0b7a1dfc395877512c61e5c3be865d0eee24b447f8739002a064c2f48109077230c416d8489024204c43de84c1025634643e88b3d0206027c0a4822d03aa21ea00cc0090ff50056037897d001200464048b4903360424307400980de00245818809001218dc008851d0169004600880150b7a002431b83f5117600643ba879702be100c4de83a301c9005600483fd1176064400a8acf1002))) (q (q (ReplayFast.packedGroup 6 0x1e5c00283e10002020409b801100b6303c1ed87f314e2002421d87a306de068a004c0810011001e00180050016005c003826d0049005e002800b1b6e00ca00ac00b026200040168c2e8007008447780070b7a1ddc4898e5901461ce40028247002a0fb43de87fd0006200200ac00b092e00da007c08f1a1201d2001c01b0005002e006800f0016000405c87fd0b861ddc39c8913149e23bc002824701a2001c03281bd0146000a007c02100a5002e0168d3b0003008c0028027001e00ac01f8015000200bc01d81371d1600d4036825d001500560028027007e003400f80331012012400a85bd0eea258c3cb80bf0eee244c04a800711fe2f1c052877d0ec61ce40078425000a091c3fe87bd000607440ea81470516151c0aa4015804e001401480450276003c006801f01a600e414c82a50b7a00cc3bb8775000e1ce447f89130f2e01ec05180150032005c0424027808e009c015800704da00bc01a4049803e200a013c0050092000400f800d00aa009c7044049803e00341eb827e801f001400f81850092003a019c4e300c600ca01fc2a5007d01261538291140a00fc03b4047803e003402f400181ce0002022c1870001010e52d8000808319dc000403f82da000201ec2f70001000e0018bcc8077352c00040399aaa000201ac20b000100c61418000805f0454000402d84620002015c233000100a611e8000803f00344048001000a007c01480c9000214b4141804b18dd00a600f8027800216f43ba87970efa1d1c00280e700aa0014123801380261ffa00fc023004e16f43bb89130e720014014801f11de01ac05183ed0ffa000c00282470da20682014c5bd0eee244c0158004804f001401385bd0eee244c00280290057007c72c4029800a007c477800701460fb43fe800311de001c52785bd0eee1ce44898005048e00ba013c001092a038c152816c8043001400fc17700010056000810d0971001600680051012008c40187e50b7a1ddc3ba89130f2e258c05280bf0131002e1f9841506460f7a003c5bd122a01aa002c001000e0014112800b09160c72005c005044a001c0b780b90046002c2de87770042155c00a8279013a017409b821e802b00ac1938d430435002e11284950015001e00a80071012008c00287ff0b7a1dd43cb809b12c61df43a386f30eee1b3448988ff017200a403084250b061f943de813d005a0334013866d10ba1acc349801f0ff20b8c50882c707221a1c0608879028607ac13a847915162e1403e401f800212841d083c30392011c17a815f0086007a014c7ff0b7a1ddc3ba87970136244c47f87e50ffa0b6409e802d1646033443d40078046001c3ff88090002001411285bd0eee1df43ba87470f2e00a408d8a5a805323fc48987e50ffa0b6401680cd009d001e000813b000a089403480350ffe1fe400185bd0eee244c47f87390fca1ff422182c7000e042a00ac023001f20242de80670ff50016011800d000a003c00a80290b7e1dd43cb877d0ec61ddc48980810076200c01c807b00d620241f080a304da00c4400853b1d3601340508044806300040188a13026e31bc0e280b10156037426a844108760db468e403b8052394c002800f002a00a42718081007600c600080311ab203d46948419019e036201dc00509c6003c2df87750f2e20240188537014d00e649281508053000400a800f000a122c33b4017800623bc5a58129058e005a00ac015001e2434010c8ef0e7220043fc826f0ff9006601c88aa802b005400687e5101216fc3bb8913016a1dd43cb8019100601ac4e28bb90146011200cca290ff9005e165814e802b003c0028583003216fc3bb877d0e7223fc48986f30042109401484e3153601ac000826d0126005c3f387eb002a1eec0e282c7149a2d6c223803f0f51005e000826d04ea1fe43fe87bd05960b1c5268b5b002e00ec07e870104262cb411987aa805300142ab800f00610086006807f00b2054200cc1830009003e00680050042123c020800f007a16fc3ba87970eee00a4489807910121f94008842505e62a2c00c88028083000427180c4807b00040108125000900a600280210002123c09b811519c62a840584021801a00140148041007a20242df87771226034403580a302a2109417987e504ea00843de404188c600f60078802803309d405185c10eea1e5c3bb874d007a14ec4f08be10496006201ec0210f8900a624e8036801f0034000803d0742001424a800f0052010417a81c901c6059400f83291b22106445a4029800a17043bb8913005223bc72c88011012025c05185c10eee1dd43cb874d0fca09d4016808b0176153c0b38018801f00040988231001d00f6006800100fe001424a85c10eee1dd447f89130f2e054427180490afe049450782f5057e090c6d882ff014e14dc01e4049892a155c0c189910b521db40ef403781120002002c00d000900d66b58000805f01945e64005804620243ff80050b7e1ddc3ba89130f2e1f940038803012202544e280d515e900263f9843c800b20243ff8001005e160c00485bf0eee1df43ba88ff12261b34379879712c601244978047000a01843f2813d0ff2026c01682e3142210b40668687004e19cc3338037006a1acc13a80bd00fa2e1404b40498b7e1dd43cb877d0e8e1ddc3a6891311fe20040af809b0a9211244df8c030822) (ReplayFast.packedGroup 2 0x122c01781370082274c464800f090600c453382648013000c0038005026e00f2003c809000e1ffc2df877711fe1dd43cb877d0e8e1d8c4898005048e2d544018ab711be03340e1801c800f008440485bf000a091c3ba87970efa1d1c00940038046003400585bd0eee244c0038e59000602b413680150eea)) (q (ReplayFast.packedGroup 1 0x1c0048003001602040028001005e04dc02880fb02ea01cc24780dd001e364426884370876081c0f6400f800e00242df87750f2e0044005c003000a) (ReplayFast.packedGroup 0 0x37800d004600140018001017208940878042800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464014 : (runProg 6 (evenMask 217) (s2464014,get4 s2464014 0) p2464014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h44 h45 h52 h58 h59 h64 h91 h96 h105 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u109 := (R (R (R Z4093 u32 32) u45 45) u96 96)
  have u106 := (R u121 (R u109 (R u105 Z2096 105) 109) 121)
  have u107 := (R u121 (R u109 (R u105 Z2102 105) 109) 121)
  have u97 := (R u121 (R u109 (R u105 Z2107 105) 109) 121)
  have u73 := (R u121 (R u109 (R u105 Z2109 105) 109) 121)
  have u42 := (R (R (R Z4091 u32 32) u96 96) u106 106)
  have u43 := (R (R (R Z4092 u32 32) u96 96) u107 107)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z792 81)
  have good : Claims4 f s2464014 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4097 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1292 u58 58),(R Z2381 u106 106),(R (R Z3206 u122 122) u125 125)⟩,⟨Z578,Z1512,(R (R Z2641 u113 113) u123 123),Z3422⟩,⟨Z858,Z1828,Z2770,Z3696⟩,⟨(R u6 Z1063 6),Z2016,Z2858,Z3864⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4143,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R u91 Z1373 91) u123 123),(R u109 Z2424 109),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u6 Z651 6),(R (R Z1559 u27 27) u32 32),Z2685,Z3495⟩,⟨Z898,(R (R Z1876 u5 5) u45 45),Z2792,Z3750⟩,⟨(R u70 Z1102 70),Z2054,Z2900,Z3885⟩⟩,⟨⟨⟨(R u42 Z431 42),Z4159,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1417,Z2487,(R Z3315 u96 96)⟩,⟨(R u7 Z697 7),(R u42 Z1695 42),Z2704,Z3566⟩,⟨Z956,(R u70 Z1938 70),Z2811,Z3784⟩,⟨(R u71 Z1146 71),Z2266,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4040⟩⟩,⟨⟨Z527,Z1468,Z2580,Z3339⟩,⟨Z735,Z1752,(R (R Z2752 u113 113) u125 125),Z3620⟩,⟨Z1002,(R u7 Z1974 7),Z2838,Z3828⟩,⟨(R (R Z1213 u72 72) u96 96),Z2329,(R u57 Z3116 57),Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z4101 u32 32) u96 96),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1306,(R u43 Z2389 43),Z3211⟩,⟨(R (R Z602 u5 5) u45 45),Z1517,(R (R Z2646 u113 113) u123 123),Z3434⟩,⟨(R (R Z868 u2 2) u17 17),Z1837,Z2778,Z3712⟩,⟨(R u6 Z1071 6),Z2025,(R (R Z2880 u52 52) u64 64),Z3873⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4147,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1390,(R (R Z2456 u44 44) u64 64),Z3292⟩,⟨(R u70 Z667 70),Z1575,Z2689,Z3506⟩,⟨(R u81 Z925 81),(R (R Z1901 u69 69) u97 97),Z2797,Z3760⟩,⟨(R u7 Z1113 7),(R Z2062 u72 72),Z2907,Z4018⟩⟩,⟨⟨⟨(R u42 Z440 42),Z4163,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1429,(R u57 Z2499 57),Z3319⟩,⟨(R u7 Z704 7),Z1705,Z2722,Z3583⟩,⟨(R Z973 u52 52),(R u70 Z1946 70),Z2817,Z3791⟩,⟨(R u71 Z1153 71),(R (R Z2270 u106 106) u107 107),Z3096,Z4045⟩⟩,⟨⟨Z554,(R (R Z1479 u89 89) u125 125),(R (R Z2589 u113 113) u122 122),Z3373⟩,⟨Z766,(R Z1769 u3 3),Z2756,Z3645⟩,⟨(R (R Z1025 u5 5) u17 17),(R u71 Z1988 71),Z2843,Z3833⟩,⟨(R u57 Z1226 57),Z2343,Z3158,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4108,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z1320 u89 89) u122 122),(R u43 Z2401 43),(R (R Z3233 u59 59) u64 64)⟩,⟨(R (R Z627 u69 69) u73 73),(R Z1529 u96 96),Z2677,Z3445⟩,⟨(R u81 Z876 81),Z1846,Z2783,Z3718⟩,⟨(R u6 Z1077 6),(R Z2035 u8 8),Z2886,Z3877⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4151,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u91 Z1403 91),(R (R Z2461 u44 44) u64 64),Z3298⟩,⟨(R u70 Z677 70),(R Z1584 u96 96),Z2693,Z3519⟩,⟨(R u91 Z933 91),(R u6 Z1915 6),Z2803,Z3767⟩,⟨(R u7 Z1124 7),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z2911,Z4026⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u73 73) u106 106),Z4167,(R (R (R Z472 u66 66) u73 73) u106 106),(R (R (R Z472 u66 66) u73 73) u106 106)⟩,Z1450,Z2541,Z3323⟩,⟨(R u71 Z720 71),Z1731,Z2726,Z3596⟩,⟨Z987,(R u70 Z1951 70),Z2823,Z3806⟩,⟨Z1163,(R u109 Z2306 109),(R (R Z3100 u122 122) u123 123),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨Z558,Z1487,Z2594,Z3380⟩,⟨(R (R Z786 u72 72) u96 96),(R (R (R Z1798 u67 67) u97 97) u107 107),Z2760,Z3654⟩,⟨(R u81 Z1037 81),(R u71 Z1997 71),Z2847,Z3840⟩,⟨Z1271,(R Z2353 u45 45),(R (R Z3181 u58 58) u64 64),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4112,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u91 Z1365 91),(R u109 Z2412 109),Z3245⟩,⟨(R u6 Z644 6),Z1534,Z2681,Z3472⟩,⟨Z884,Z1850,Z2787,Z3724⟩,⟨(R u70 Z1095 70),Z2045,Z2892,Z3881⟩⟩,⟨⟨⟨(R Z391 u41 41),Z4155,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u91 Z1410 91),Z2483,Z3307⟩,⟨(R u7 Z688 7),(R u1 Z1653 1),Z2697,Z3550⟩,⟨(R u91 Z942 91),(R u6 Z1923 6),Z2807,Z3776⟩,⟨(R u7 Z1130 7),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4032⟩⟩,⟨⟨(R u43 Z487 43),Z1454,(R (R Z2563 u52 52) u58 58),Z3331⟩,⟨(R u71 Z727 71),(R (R Z1745 u66 66) u106 106),Z2742,Z3608⟩,⟨Z994,(R u7 Z1967 7),Z2834,Z3818⟩,⟨(R (R Z1187 u8 8) u32 32),(R u109 (R u105 Z2313 105) 109),(R Z3104 u122 122),Z4057⟩⟩,⟨⟨Z572,Z1499,(R (R Z2618 u52 52) u59 59),Z3386⟩,⟨(R u81 (R u65 Z830 65) 81),(R (R Z1823 u44 44) u52 52),Z2765,Z3665⟩,⟨Z1045,(R u71 Z2003 71),Z2854,Z3860⟩,⟨Z1277,(R u109 Z2363 109),Z3199,(R (R Z4090 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),(R (R Z4098 u32 32) u96 96),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17)⟩,(R Z1293 u58 58),Z2382,(R (R Z3207 u122 122) u125 125)⟩,⟨Z579,Z1513,(R (R Z2642 u113 113) u123 123),Z3424⟩,⟨Z860,Z1830,Z2771,Z3707⟩,⟨(R u6 Z1065 6),Z2019,Z2859,Z3866⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4144,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R Z2433 u107 107),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u6 Z653 6),(R u91 Z1571 91),Z2686,Z3498⟩,⟨Z905,(R u109 Z1880 109),Z2793,Z3756⟩,⟨(R u70 Z1103 70),(R Z2059 u72 72),Z2902,Z3886⟩⟩,⟨⟨⟨Z433,Z4160,Z433,Z433⟩,Z1421,(R u57 Z2490 57),(R Z3316 u96 96)⟩,⟨(R u7 Z700 7),(R u42 Z1698 42),Z2707,Z3568⟩,⟨Z959,(R u70 Z1940 70),Z2813,Z3786⟩,⟨(R u71 Z1148 71),Z2267,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4042⟩⟩,⟨⟨Z528,(R (R Z1476 u89 89) u125 125),Z2583,Z3341⟩,⟨Z739,(R u43 Z1754 43),Z2753,Z3623⟩,⟨Z1004,(R u7 Z1976 7),Z2839,Z3829⟩,⟨(R (R Z1214 u72 72) u96 96),(R u42 Z2340 42),(R u57 Z3118 57),Z4062⟩⟩⟩,⟨⟨⟨⟨Z187,Z4105,Z187,Z187⟩,(R (R Z1317 u89 89) u122 122),Z2390,Z3225⟩,⟨(R u109 Z610 109),Z1525,Z2674,Z3437⟩,⟨(R u81 Z872 81),Z1839,Z2780,Z3713⟩,⟨(R u6 Z1073 6),Z2028,(R (R Z2881 u52 52) u64 64),Z3874⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4148,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1391,(R (R Z2458 u44 44) u64 64),Z3293⟩,⟨(R u70 Z670 70),Z1576,Z2690,Z3509⟩,⟨(R u91 (R u81 Z926 81) 91),Z1905,Z2800,Z3762⟩,⟨(R u7 Z1116 7),(R Z2063 u72 72),Z2908,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨⟨Z459,Z4164,Z459,Z459⟩,Z1430,(R u57 Z2502 57),Z3320⟩,⟨(R u7 Z706 7),(R u42 Z1707 42),Z2723,Z3589⟩,⟨(R Z976 u52 52),(R u70 Z1947 70),Z2819,Z3801⟩,⟨(R u71 Z1155 71),(R (R Z2271 u106 106) u107 107),Z3097,Z4046⟩⟩,⟨⟨Z555,(R (R Z1480 u89 89) u125 125),(R (R Z2591 u113 113) u122 122),Z3375⟩,⟨Z769,Z1778,Z2757,Z3651⟩,⟨(R (R Z1027 u5 5) u17 17),(R u71 Z1991 71),Z2844,Z3835⟩,⟨(R u57 Z1235 57),Z2345,Z3178,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4109,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1321 u122 122),(R Z2406 u45 45),(R (R Z3234 u59 59) u64 64)⟩,⟨Z633,(R Z1530 u96 96),Z2678,Z3446⟩,⟨(R u81 Z878 81),Z1847,Z2784,Z3719⟩,⟨(R u70 Z1086 70),Z2039,Z2888,Z3878⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4152,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u91 Z1404 91),Z2467,Z3301⟩,⟨(R u70 Z679 70),(R u1 Z1644 1),Z2694,Z3524⟩,⟨(R u91 (R u81 Z935 81) 91),(R u6 Z1918 6),Z2804,Z3769⟩,⟨(R u7 Z1126 7),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),(R u57 Z2923 57),Z4027⟩⟩,⟨⟨Z474,Z1451,Z2548,Z3325⟩,⟨(R u71 Z721 71),(R (R (R Z1741 u66 66) u97 97) u106 106),Z2729,Z3602⟩,⟨Z990,Z1952,Z2824,Z3810⟩,⟨Z1170,(R u109 (R u105 Z2307 105) 109),(R (R Z3101 u122 122) u123 123),Z4051⟩⟩,⟨⟨Z559,Z1488,Z2606,Z3382⟩,⟨(R (R Z789 u72 72) u96 96),Z1799,Z2761,Z3656⟩,⟨Z1039,(R u71 Z1999 71),Z2849,Z3854⟩,⟨Z1272,(R u109 Z2357 109),(R Z3183 u58 58),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4140,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2416,Z3246⟩,⟨(R u6 Z647 6),Z1549,Z2682,Z3488⟩,⟨Z886,Z1851,Z2788,Z3742⟩,⟨(R u70 Z1097 70),Z2048,Z2896,Z3882⟩⟩,⟨⟨⟨Z421,Z4156,Z421,Z421⟩,(R u91 Z1411 91),Z2484,(R Z3312 u96 96)⟩,⟨(R u7 Z691 7),(R u1 Z1656 1),Z2698,Z3559⟩,⟨Z951,(R u6 Z1924 6),Z2808,Z3778⟩,⟨(R u71 Z1139 71),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3052,Z4034⟩⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z1456,(R (R Z2565 u52 52) u58 58),Z3333⟩,⟨(R u71 Z729 71),Z1746,(R (R Z2747 u113 113) u125 125),Z3610⟩,⟨Z998,(R u7 Z1968 7),Z2835,Z3823⟩,⟨Z1196,(R u109 (R u105 Z2315 105) 109),(R u57 Z3106 57),Z4058⟩⟩,⟨⟨Z574,Z1500,(R (R Z2619 u52 52) u59 59),Z3388⟩,⟨(R (R (R u81 Z840 81) u89 89) u113 113),(R (R Z1824 u44 44) u52 52),Z2766,Z3670⟩,⟨(R u81 Z1048 81),(R u71 Z2004 71),Z2855,Z3861⟩,⟨Z1283,(R u109 Z2365 109),Z3200,(R (R Z4094 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,(R (R Z4099 u32 32) u96 96),Z161,Z161⟩,(R Z1294 u58 58),(R u43 Z2387 43),(R (R Z3209 u122 122) u125 125)⟩,⟨Z580,Z1514,(R (R Z2644 u113 113) u123 123),Z3425⟩,⟨Z863,Z1833,Z2776,Z3708⟩,⟨(R u6 Z1067 6),Z2022,Z2862,Z3868⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4145,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1375,Z2435,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u70 Z661 70),(R u91 Z1572 91),Z2687,Z3500⟩,⟨(R (R (R Z919 u3 3) u17 17) u27 27),(R u109 Z1886 109),Z2794,Z3758⟩,⟨Z1105,(R Z2060 u72 72),Z2903,Z4015⟩⟩,⟨⟨⟨(R u42 Z434 42),Z4161,(R u42 Z434 42),(R u42 Z434 42)⟩,(R Z1427 u96 96),(R u57 Z2493 57),Z3317⟩,⟨(R u7 Z701 7),(R u42 Z1701 42),Z2713,Z3569⟩,⟨Z962,(R u70 Z1941 70),Z2814,Z3787⟩,⟨(R u71 Z1150 71),Z2268,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4043⟩⟩,⟨⟨(R Z551 u44 44),(R (R Z1477 u89 89) u125 125),Z2586,Z3351⟩,⟨Z752,(R u43 Z1760 43),Z2754,Z3632⟩,⟨Z1013,(R u7 Z1977 7),Z2840,Z3830⟩,⟨(R (R Z1215 u72 72) u96 96),(R u42 Z2341 42),(R u57 Z3123 57),(R (R Z4077 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4106,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R (R Z1318 u89 89) u122 122),Z2392,Z3231⟩,⟨(R u109 Z616 109),Z1526,Z2675,Z3441⟩,⟨(R u81 Z873 81),Z1841,Z2781,Z3715⟩,⟨(R u6 Z1074 6),(R Z2033 u8 8),(R (R Z2884 u52 52) u64 64),Z3875⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4149,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1395,(R Z2459 u64 64),Z3295⟩,⟨(R u70 Z673 70),(R u91 Z1578 91),Z2691,Z3512⟩,⟨(R u81 Z928 81),(R u6 Z1912 6),Z2801,Z3763⟩,⟨(R u7 Z1118 7),(R u42 Z2135 42),Z2909,Z4020⟩⟩,⟨⟨⟨(R (R (R Z469 u66 66) u73 73) u106 106),Z4165,(R (R (R Z469 u66 66) u73 73) u106 106),(R (R (R Z469 u66 66) u73 73) u106 106)⟩,Z1433,(R u57 Z2505 57),Z3321⟩,⟨(R u71 Z714 71),(R u42 Z1710 42),Z2724,Z3591⟩,⟨(R Z977 u52 52),(R u70 Z1949 70),Z2820,Z3803⟩,⟨(R u71 Z1156 71),(R (R Z2272 u106 106) u107 107),Z3098,Z4047⟩⟩,⟨⟨Z556,Z1481,(R (R Z2592 u113 113) u122 122),Z3376⟩,⟨Z772,(R (R (R Z1794 u67 67) u97 97) u107 107),Z2758,Z3652⟩,⟨Z1032,(R u71 Z1993 71),Z2845,Z3837⟩,⟨(R (R Z1237 u17 17) u27 27),(R u42 Z2346 42),(R (R Z3179 u58 58) u64 64),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4110,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u91 Z1353 91),(R u109 Z2410 109),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u6 Z638 6),(R Z1531 u96 96),Z2679,Z3469⟩,⟨(R u81 Z880 81),Z1848,Z2785,Z3721⟩,⟨(R u70 Z1091 70),Z2040,Z2890,Z3879⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4153,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u91 Z1405 91),Z2472,Z3302⟩,⟨Z682,(R u1 Z1647 1),Z2695,Z3545⟩,⟨(R u81 Z937 81),(R u6 Z1920 6),Z2805,Z3773⟩,⟨(R u7 Z1127 7),(R (R u42 (R Z2142 u41 41) 42) u58 58),(R u57 Z2925 57),Z4028⟩⟩,⟨⟨(R u43 Z478 43),Z1452,Z2551,Z3327⟩,⟨(R u71 Z723 71),(R (R (R Z1743 u66 66) u97 97) u106 106),Z2730,Z3603⟩,⟨Z991,Z1958,Z2829,Z3816⟩,⟨Z1176,(R u109 (R u105 Z2309 105) 109),(R (R Z3102 u122 122) u123 123),Z4055⟩⟩,⟨⟨Z560,Z1490,(R (R Z2615 u52 52) u59 59),Z3384⟩,⟨(R u81 (R u65 Z821 65) 81),Z1800,Z2762,Z3661⟩,⟨(R u81 Z1041 81),(R u71 Z2000 71),Z2850,Z3858⟩,⟨Z1274,(R u109 Z2358 109),(R (R Z3184 u58 58) u64 64),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4141,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2418,Z3247⟩,⟨(R u6 Z648 6),Z1550,Z2683,Z3489⟩,⟨Z889,Z1852,Z2790,Z3743⟩,⟨(R u70 Z1099 70),Z2049,Z2897,Z3883⟩⟩,⟨⟨⟨Z424,Z4157,Z424,Z424⟩,Z1415,Z2485,(R Z3313 u96 96)⟩,⟨(R u7 Z694 7),(R Z1661 u41 41),Z2699,Z3563⟩,⟨Z952,(R u6 Z1925 6),Z2809,Z3780⟩,⟨(R u71 Z1142 71),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u91 Z506 91),Z1457,(R (R Z2567 u52 52) u58 58),Z3335⟩,⟨(R u71 Z730 71),(R u43 Z1748 43),(R (R Z2748 u113 113) u125 125),Z3611⟩,⟨Z1000,(R u7 Z1971 7),Z2836,Z3826⟩,⟨Z1202,(R u109 (R u105 Z2320 105) 109),(R u57 Z3110 57),Z4059⟩⟩,⟨⟨Z575,(R Z1502 u32 32),Z2627,Z3390⟩,⟨Z845,(R (R Z1825 u44 44) u52 52),Z2767,Z3689⟩,⟨(R Z1054 u69 69),Z2005,Z2856,Z3862⟩,⟨Z1286,Z2369,Z3204,(R (R Z4095 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z4100 u32 32) u96 96),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1295 u58 58),(R u43 Z2388 43),(R Z3210 u122 122)⟩,⟨Z592,Z1516,(R Z2645 u123 123),Z3427⟩,⟨(R (R Z866 u2 2) u17 17),Z1836,Z2777,Z3710⟩,⟨(R u6 Z1069 6),Z2023,Z2863,Z3872⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4146,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1389,Z2437,Z3291⟩,⟨(R u70 Z664 70),(R u91 Z1573 91),Z2688,Z3501⟩,⟨(R (R (R Z924 u3 3) u17 17) u27 27),(R u109 Z1892 109),Z2796,Z3759⟩,⟨Z1110,(R Z2061 u72 72),Z2906,Z4016⟩⟩,⟨⟨⟨(R u42 Z437 42),Z4162,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1428,(R u57 Z2496 57),Z3318⟩,⟨(R u7 Z703 7),(R u42 Z1704 42),Z2721,Z3570⟩,⟨Z968,(R u70 Z1944 70),Z2815,Z3789⟩,⟨(R u71 Z1152 71),Z2269,Z3095,Z4044⟩⟩,⟨⟨(R Z553 u44 44),(R Z1478 u125 125),(R (R Z2588 u113 113) u122 122),Z3372⟩,⟨(R (R Z760 u8 8) u32 32),(R u43 Z1763 43),Z2755,Z3641⟩,⟨Z1019,(R u7 Z1978 7),Z2841,Z3831⟩,⟨(R u57 Z1223 57),(R u42 Z2342 42),(R Z3129 u45 45),Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4107,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R (R Z1319 u89 89) u122 122),(R u43 Z2399 43),(R (R Z3232 u59 59) u64 64)⟩,⟨(R u109 Z622 109),(R Z1528 u96 96),Z2676,Z3443⟩,⟨(R u81 Z875 81),Z1842,Z2782,Z3716⟩,⟨(R u6 Z1076 6),(R Z2034 u8 8),(R (R Z2885 u52 52) u64 64),Z3876⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4150,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1400 u27 27) u32 32),(R (R Z2460 u44 44) u64 64),Z3296⟩,⟨(R u70 Z676 70),(R u91 Z1579 91),Z2692,Z3517⟩,⟨(R u91 Z929 91),(R u6 Z1914 6),Z2802,Z3765⟩,⟨(R u7 Z1122 7),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z2910,Z4024⟩⟩,⟨⟨⟨(R (R (R Z471 u66 66) u73 73) u106 106),Z4166,(R (R (R Z471 u66 66) u73 73) u106 106),(R (R (R Z471 u66 66) u73 73) u106 106)⟩,Z1439,(R Z2511 u17 17),Z3322⟩,⟨(R u71 Z717 71),(R Z1716 u2 2),Z2725,Z3593⟩,⟨Z986,(R u70 Z1950 70),Z2821,Z3805⟩,⟨Z1158,(R (R Z2273 u106 106) u107 107),(R (R Z3099 u122 122) u123 123),Z4049⟩⟩,⟨⟨Z557,Z1486,(R Z2593 u122 122),Z3378⟩,⟨Z778,(R (R (R Z1796 u67 67) u97 97) u107 107),Z2759,Z3653⟩,⟨(R u81 Z1035 81),(R u71 Z1994 71),Z2846,Z3839⟩,⟨Z1269,(R u42 Z2348 42),(R (R Z3180 u58 58) u64 64),Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4111,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u91 Z1356 91),(R u109 Z2411 109),(R Z3237 u59 59)⟩,⟨(R u6 Z642 6),(R Z1533 u96 96),Z2680,Z3470⟩,⟨Z882,Z1849,Z2786,Z3722⟩,⟨(R u70 Z1093 70),Z2042,Z2891,Z3880⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4154,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u91 Z1409 91),Z2482,Z3304⟩,⟨Z686,(R u1 Z1650 1),Z2696,Z3546⟩,⟨(R u91 (R u81 Z939 81) 91),(R u6 Z1921 6),Z2806,Z3775⟩,⟨(R u7 Z1129 7),(R (R (R u42 Z2143 42) u44 44) u58 58),(R u57 Z2927 57),Z4030⟩⟩,⟨⟨(R u43 Z481 43),Z1453,(R (R Z2562 u52 52) u58 58),Z3328⟩,⟨(R u71 Z726 71),(R (R (R Z1744 u66 66) u97 97) u106 106),Z2736,Z3606⟩,⟨Z992,(R u7 Z1965 7),Z2833,Z3817⟩,⟨(R (R Z1184 u8 8) u32 32),(R u109 Z2311 109),(R Z3103 u123 123),Z4056⟩⟩,⟨⟨Z563,Z1491,(R (R Z2616 u52 52) u59 59),Z3385⟩,⟨(R u81 (R u65 Z824 65) 81),(R (R Z1820 u44 44) u52 52),Z2764,Z3663⟩,⟨(R u81 Z1043 81),(R u71 Z2002 71),Z2853,Z3859⟩,⟨Z1275,(R u109 Z2359 109),Z3198,Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4142,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u109 Z2422 109),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u6 Z650 6),(R (R Z1555 u27 27) u32 32),Z2684,Z3491⟩,⟨(R Z897 u66 66),(R (R Z1874 u5 5) u45 45),Z2791,Z3746⟩,⟨(R u70 Z1100 70),Z2051,Z2899,Z3884⟩⟩,⟨⟨⟨(R u42 Z425 42),Z4158,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1416,Z2486,(R Z3314 u96 96)⟩,⟨(R u7 Z695 7),Z1693,Z2700,Z3564⟩,⟨Z953,(R u70 Z1935 70),Z2810,Z3782⟩,⟨(R u71 Z1144 71),(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4036⟩⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u107 107),Z1462,Z2579,Z3337⟩,⟨(R u71 Z732 71),(R u43 Z1751 43),(R (R Z2751 u113 113) u125 125),Z3613⟩,⟨Z1001,(R u7 Z1973 7),Z2837,Z3827⟩,⟨(R (R Z1210 u72 72) u96 96),(R (R u109 Z2326 109) u125 125),(R u57 Z3112 57),Z4060⟩⟩,⟨⟨Z577,(R Z1505 u32 32),Z2630,Z3410⟩,⟨Z856,Z1826,Z2768,Z3690⟩,⟨Z1057,Z2011,Z2857,Z3863⟩,⟨(R Z1291 u58 58),Z2371,(R (R Z3205 u122 122) u125 125),(R (R Z4096 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464014 ok2464014)
